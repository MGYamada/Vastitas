// POSIX primitives for cli/Process.lean. The child owns only its ends of
// the pipes. The parent retains the process group until the terminal wait.
#include "platform.h"
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <sys/resource.h>
#include <sys/wait.h>
#ifdef __APPLE__
#include <crt_externs.h>
#include <libproc.h>
#define V_ENV (*_NSGetEnviron())
#else
#include <dirent.h>
#include <limits.h>
extern char **environ;
#define V_ENV environ
#endif

static int make_pipe(int pair[2], int parent_end) {
#ifdef __linux__
    if (pipe2(pair, O_CLOEXEC) < 0) return errno;
#else
    if (pipe(pair) < 0) return errno;
    for (int i = 0; i < 2; i++) {
        if (fcntl(pair[i], F_SETFD, FD_CLOEXEC) < 0) return errno;
    }
#endif
    if (fcntl(pair[parent_end], F_SETFL, O_NONBLOCK) < 0) return errno;
    return 0;
}

static char **arguments(b_lean_obj_arg argv) {
    size_t n = lean_array_size(argv);
    char **args = calloc(n + 1, sizeof(char *));
    if (!args) return NULL;
    for (size_t i = 0; i < n; i++) {
        const char *arg = v_cstr(lean_array_cptr(argv)[i]);
        if (!arg) { free(args); errno = EINVAL; return NULL; }
        args[i] = (char *)arg;
    }
    return args;
}

// Apply just the command's env and env_remove operations. Never mutate the
// parent environment. The CLI passes only a few toolchain or linker options.
static char **environment(b_lean_obj_arg updates) {
    char **env = V_ENV;
    size_t n = 0;
    while (env[n]) n++;
    char **copy = calloc(n + lean_array_size(updates) + 1, sizeof(char *));
    if (!copy) return NULL;
    memcpy(copy, env, n * sizeof(char *));
    for (size_t i = 0; i < lean_array_size(updates); i++) {
        const char *s = v_cstr(lean_array_cptr(updates)[i]);
        if (!s || !s[0] || s[0] == '=') { free(copy); errno = EINVAL; return NULL; }
        size_t len = strcspn(s, "=");
        for (size_t k = 0; k < n; ) {
            if (!strncmp(copy[k], s, len) && copy[k][len] == '=') copy[k] = copy[--n];
            else k++;
        }
        if (s[len] == '=') copy[n++] = (char *)s;
    }
    copy[n] = NULL;
    return copy;
}

// Start one child on exactly these descriptors. An input of -1 reads
// /dev/null. A captured tool leads its own process group. A proof worker
// (slot >= 0) leads its own session and keeps the slot open, so an
// interrupted parent cannot release the slot of a live worker.
static int launch(pid_t *pid, b_lean_obj_arg argv, b_lean_obj_arg updates, const char *cwd,
                  int in, int out, int err, int slot) {
    if (!lean_array_size(argv)) return EINVAL;
    posix_spawn_file_actions_t actions;
    posix_spawnattr_t attr;
    char **args = arguments(argv);
    if (!args) return errno;
    char **envp = environment(updates);
    int rc = envp ? 0 : errno;
    if (rc || (rc = posix_spawn_file_actions_init(&actions))) goto done;
    if ((rc = posix_spawnattr_init(&attr))) goto destroy_actions;
    sigset_t defaults;
    sigemptyset(&defaults);
    sigaddset(&defaults, SIGPIPE);
#define TRY(call) do { if ((rc = (call))) goto destroy; } while (0)
    TRY(posix_spawnattr_setpgroup(&attr, 0));
    TRY(posix_spawnattr_setsigdefault(&attr, &defaults));
    short flags = POSIX_SPAWN_SETSIGDEF | (slot < 0 ? POSIX_SPAWN_SETPGROUP : POSIX_SPAWN_SETSID);
#ifdef __APPLE__
    flags |= POSIX_SPAWN_CLOEXEC_DEFAULT;
#endif
    TRY(posix_spawnattr_setflags(&attr, flags));
#if defined(__APPLE__) && __ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__ >= 260000
    if (*cwd) TRY(posix_spawn_file_actions_addchdir(&actions, cwd));
#else
    if (*cwd) TRY(posix_spawn_file_actions_addchdir_np(&actions, cwd));
#endif
    if (in >= 0) TRY(posix_spawn_file_actions_adddup2(&actions, in, STDIN_FILENO));
    else TRY(posix_spawn_file_actions_addopen(&actions, STDIN_FILENO, "/dev/null", O_RDONLY, 0));
    TRY(posix_spawn_file_actions_adddup2(&actions, out, STDOUT_FILENO));
    TRY(posix_spawn_file_actions_adddup2(&actions, err, STDERR_FILENO));
    if (slot >= 0) {
#ifdef __APPLE__
        TRY(posix_spawn_file_actions_addinherit_np(&actions, slot));
#else
        // A duplicate onto the same number only clears close-on-exec.
        TRY(posix_spawn_file_actions_adddup2(&actions, slot, slot));
#endif
    }
    rc = posix_spawnp(pid, args[0], &actions, &attr, args, envp);
#undef TRY
destroy:
    posix_spawnattr_destroy(&attr);
destroy_actions:
    posix_spawn_file_actions_destroy(&actions);
done:
    free(args);
    free(envp);
    return rc;
}

lean_obj_res vhost_spawn(b_lean_obj_arg argv, b_lean_obj_arg updates,
                         b_lean_obj_arg dir, uint8_t input) {
    V_PATH(cwd, dir);
    pid_t pid;
    int in[2] = {-1,-1}, out[2] = {-1,-1}, err[2] = {-1,-1};
    int rc = input ? make_pipe(in, 1) : 0;
    if (!rc) rc = make_pipe(out, 0);
    if (!rc) rc = make_pipe(err, 0);
    if (!rc) rc = launch(&pid, argv, updates, cwd, in[0], out[1], err[1], -1);
    if (in[0] >= 0) close(in[0]);
    if (out[1] >= 0) close(out[1]);
    if (err[1] >= 0) close(err[1]);
    if (rc) {
        if (in[1] >= 0) close(in[1]);
        if (out[0] >= 0) close(out[0]);
        if (err[0] >= 0) close(err[0]);
        return v_errno(rc);
    }
    return v_ok(vhost_child(pid, input ? in[1] : 0, out[0], err[0]));
}

lean_obj_res vhost_worker(b_lean_obj_arg argv, b_lean_obj_arg updates, b_lean_obj_arg dir,
                          uint32_t out, uint32_t err, uint32_t slot) {
    V_PATH(cwd, dir);
    pid_t pid;
    int rc = launch(&pid, argv, updates, cwd, -1, (int)out, (int)err, (int)slot);
    return rc ? v_errno(rc) : v_ok(lean_box_uint32((uint32_t)pid));
}

static uint64_t micros(struct timeval t) {
    return (uint64_t)t.tv_sec * 1000000 + (uint64_t)t.tv_usec;
}

// Reap a finished or killed leader. The figures cover the leader and the
// children that it waited for. ru_maxrss is in bytes only on Apple systems.
lean_obj_res vhost_reap(uint32_t pid) {
    int status;
    struct rusage use;
    pid_t result;
    do result = wait4((pid_t)pid, &status, 0, &use);
    while (result < 0 && errno == EINTR);
    if (result < 0) return v_errno(errno);
#ifdef __APPLE__
    const uint64_t unit = 1;
#else
    const uint64_t unit = 1024;
#endif
    return v_ok(vhost_usage((uint32_t)status, micros(use.ru_utime), micros(use.ru_stime),
                            (uint64_t)use.ru_maxrss * unit));
}

// Wait only when no pipe made progress. Readiness wakes the pump
// immediately even for multi-megabyte duplex requests. A finite timeout
// keeps leader exit, interrupted syscalls and cleanup deadlines observable.
lean_obj_res vhost_ready(uint32_t input, uint32_t out, uint32_t err, uint32_t timeout) {
    struct pollfd pipes[] = {
        {input ? (int)input : -1, POLLOUT, 0},
        {out ? (int)out : -1, POLLIN, 0},
        {err ? (int)err : -1, POLLIN, 0}
    };
    if (poll(pipes, 3, (int)timeout) < 0 && errno != EINTR) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_read(uint32_t fd, size_t cap) {
    if (cap > 65536) return v_errno(EINVAL);
    lean_object *b = lean_alloc_sarray(1, 0, cap);
    ssize_t got = read(fd, lean_sarray_cptr(b), cap);
    if (got < 0) {
        int e = errno;
        lean_dec(b);
        if (e == EAGAIN || e == EWOULDBLOCK || e == EINTR) return v_ok(lean_box(0));
        return v_errno(e);
    }
    lean_sarray_set_size(b, got);
    return v_ok(v_some(b));
}

// The only borrowed pointer is the caller's live request. Do not duplicate
// up to 1 GiB to construct a Lean ByteArray.
lean_obj_res vhost_write_request(uint32_t fd, size_t ptr, size_t size, size_t start) {
    if (!ptr || start >= size) return v_errno(EINVAL);
    size_t n = size - start;
    ssize_t sent = write(fd, (const uint8_t *)ptr + start, n > 65536 ? 65536 : n);
    if (sent >= 0) start += sent;
    else if (errno == EPIPE) start = size;
    else if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) return v_errno(errno);
    return v_ok(lean_box_usize(start));
}

uint8_t vhost_holds(size_t ptr, size_t size, b_lean_obj_arg bytes) {
    return size == lean_sarray_size(bytes) &&
           (size == 0 || memcmp((const void *)ptr, lean_sarray_cptr(bytes), size) == 0);
}

lean_obj_res vhost_close(uint32_t fd) {
    if (fd > 2) close(fd);
    return lean_box(0);
}

lean_obj_res vhost_poll(uint32_t pid) {
    siginfo_t info = {0};
    int rc;
    do rc = waitid(P_PID, pid, &info, WEXITED | WNOHANG | WNOWAIT);
    while (rc < 0 && errno == EINTR);
    if (rc < 0) return v_errno(errno);
    return v_ok(lean_box(info.si_pid == (pid_t)pid));
}

// Observe real group probes and signal attempts in the Rust regression
// tests without keeping any history or touching another test thread.
static _Thread_local uint32_t probes, signals;
uint64_t vhost_process_observations(void) { return ((uint64_t)probes << 32) | signals; }

#ifdef VASTITAS_TEST_PROBES
static _Thread_local int deny_listing;
void vhost_deny_group_listing(int deny) { deny_listing = deny; }
#endif

// A signal-0 probe would also see the unreaped group leader.
lean_obj_res vhost_others(uint32_t group) {
    probes++;
    int found = 0;
#ifdef __APPLE__
    pid_t members[2] = {0};
    errno = 0;
    int count;
#ifdef VASTITAS_TEST_PROBES
    if (deny_listing) { count = 0; errno = EACCES; }
    else
#endif
    count = proc_listpgrppids(group, members, sizeof(members));
    // libproc returns zero on failure as well as for an empty listing.
    if (count < 0 || (!count && errno)) return v_errno(errno ? errno : EIO);
    for (int i = 0; i < 2; i++) {
        if (members[i] > 0 && members[i] != (pid_t)group) found = 1;
    }
#else
#ifdef VASTITAS_TEST_PROBES
    if (deny_listing) return v_errno(EACCES);
#endif
    DIR *dir = opendir("/proc");
    if (!dir) return v_errno(errno);
    int saw_leader = 0;
    for (;;) {
        errno = 0;
        struct dirent *e = readdir(dir);
        if (!e) {
            int error = errno;
            closedir(dir);
            if (error) return v_errno(error);
            // An empty mount point is not evidence of an empty group.
            if (!saw_leader) return v_errno(ENOENT);
            break;
        }
        const char *s = e->d_name;
        int pid = 0;
        while (*s >= '0' && *s <= '9' && pid <= (INT_MAX - (*s - '0')) / 10)
            pid = pid * 10 + (*s++ - '0');
        if (*s || !pid) continue;
        if (pid == (pid_t)group) {
            saw_leader = 1;
            continue;
        }
        if (getpgid(pid) == (pid_t)group) {
            found = 1;
            closedir(dir);
            break;
        }
    }
#endif
    return v_ok(lean_box(found));
}

lean_obj_res vhost_kill(uint32_t pid, uint32_t sig) {
    signals++;
    if ((pid_t)pid > 1) killpg((pid_t)pid, sig);
    return lean_box(0);
}

lean_obj_res vhost_wait(uint32_t pid) {
    int status;
    pid_t result;
    do result = waitpid(pid, &status, WNOHANG);
    while (result < 0 && errno == EINTR);
    if (result < 0) return v_errno(errno);
    return v_ok(result ? v_some(lean_box_uint32((uint32_t)status)) : lean_box(0));
}
