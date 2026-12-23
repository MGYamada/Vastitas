// Primitive Unix operations missing from Init. Lean owns the policy.
#include "platform.h"
#include <dirent.h>
#include <ftw.h>
#include <limits.h>
#include <signal.h>
#include <sys/stat.h>
#include <time.h>

static lean_obj_res file_info(const struct stat *s) {
    return vhost_info((uint64_t)s->st_dev, s->st_ino, (uint64_t)s->st_size,
                      s->st_mode, s->st_uid, s->st_nlink);
}

lean_obj_res vhost_stat(b_lean_obj_arg path, uint8_t follow, uint8_t optional) {
    V_PATH(p, path);
    struct stat s;
    if ((follow ? stat(p, &s) : lstat(p, &s)) < 0) {
        if (optional && errno == ENOENT) return v_ok(lean_box(0));
        return v_errno(errno);
    }
    return v_ok(v_some(file_info(&s)));
}

// The final target, or none below a missing name or a regular file.
lean_obj_res vhost_find(b_lean_obj_arg path) {
    V_PATH(p, path);
    struct stat s;
    if (stat(p, &s) == 0) return v_ok(v_some(file_info(&s)));
    return errno == ENOENT || errno == ENOTDIR ? v_ok(lean_box(0)) : v_errno(errno);
}

lean_obj_res vhost_entries(b_lean_obj_arg path) {
    V_PATH(p, path);
    DIR *directory = opendir(p);
    if (!directory) return v_errno(errno);
    lean_object *names = lean_mk_empty_array();
    struct dirent *entry;
    while (errno = 0, entry = readdir(directory))
        names = lean_array_push(names, v_path(entry->d_name));
    int error = errno;
    closedir(directory);
    if (!error) return v_ok(names);
    lean_dec(names);
    return v_errno(error);
}

lean_obj_res vhost_fstat(uint32_t fd) {
    struct stat s;
    if (fstat(fd, &s) < 0) return v_errno(errno);
    return v_ok(file_info(&s));
}

static lean_obj_res owned_path(char *p) {
    if (!p) return v_errno(errno);
    lean_object *out = v_path(p);
    free(p);
    return v_ok(out);
}

lean_obj_res vhost_realpath(b_lean_obj_arg path) {
    V_PATH(p, path);
    return owned_path(realpath(p, NULL));
}

#ifdef VASTITAS_TEST_PROBES
// The variables of a test thread that locate its toolchain and its oracle.
static _Thread_local const char *test_elan_home, *test_user_home, *test_oracle_root;
void vhost_test_variables(const char *elan_home, const char *home) {
    test_elan_home = elan_home;
    test_user_home = home;
}
void vhost_test_oracle(const char *root) { test_oracle_root = root; }
#endif

lean_obj_res vhost_getenv(b_lean_obj_arg name) {
    const char *key = lean_string_cstr(name);
#ifdef VASTITAS_TEST_PROBES
    if (test_elan_home && !strcmp(key, "ELAN_HOME")) return v_some(v_path(test_elan_home));
    if (test_user_home && !strcmp(key, "HOME")) return v_some(v_path(test_user_home));
    if (test_oracle_root && !strcmp(key, "VASTITAS_ORACLE_ROOT"))
        return v_some(v_path(test_oracle_root));
#endif
    const char *value = getenv(key);
    return value ? v_some(v_path(value)) : lean_box(0);
}

lean_obj_res vhost_getcwd(void) { return owned_path(getcwd(NULL, 0)); }

lean_obj_res vhost_user_temp(void) {
#ifdef __APPLE__
    char path[PATH_MAX];
    size_t n = confstr(_CS_DARWIN_USER_TEMP_DIR, path, sizeof(path));
    if (n > 1 && n <= sizeof(path) && path[0] == '/') return v_some(v_path(path));
#endif
    return lean_box(0);
}

lean_obj_res vhost_mkdtemp(lean_obj_arg path) {
    const char *name = v_cstr(path);
    char *buf = name ? strdup(name) : NULL;
    int error = name ? ENOMEM : EINVAL;
    lean_dec(path);
    if (!buf) return v_errno(error);
    if (!mkdtemp(buf)) {
        error = errno;
        free(buf);
        return v_errno(error);
    }
    if (chmod(buf, 0700) < 0) {
        error = errno;
        rmdir(buf);
        free(buf);
        return v_errno(error);
    }
    return owned_path(buf);
}

lean_obj_res vhost_unlink(b_lean_obj_arg path) {
    V_PATH(p, path);
    if (unlink(p) < 0) return v_errno(errno);
    return v_unit();
}

static int remove_entry(const char *path, const struct stat *s, int kind, struct FTW *walk) {
    (void)s;
    (void)walk;
    return kind == FTW_DP ? rmdir(path) : unlink(path);
}

// Visit children before parents. Never follow links left by a checker.
lean_obj_res vhost_remove_tree(b_lean_obj_arg path) {
    V_PATH(p, path);
    if (nftw(p, remove_entry, 16, FTW_DEPTH | FTW_PHYS | FTW_MOUNT) != 0)
        return v_errno(errno);
    return v_unit();
}

// Only publish a number from the async signal handler. The supervisor runs
// in ordinary control flow and retains ownership of the child until wait.
static volatile sig_atomic_t received;
static void on_signal(int n) { received = n; }

#ifdef VASTITAS_TEST_PROBES
// A simulated signal for one test thread, `delay` milliseconds from now. A
// negative delay withdraws it.
static _Thread_local int64_t simulated = -1;
static int64_t clock_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}
void vhost_test_interrupt(int64_t delay) { simulated = delay < 0 ? -1 : clock_ms() + delay; }
#endif

uint32_t vhost_signal(void) {
#ifdef VASTITAS_TEST_PROBES
    if (simulated >= 0 && clock_ms() >= simulated) return SIGINT;
#endif
    return (uint32_t)received;
}

lean_obj_res vhost_install(void) {
    struct sigaction sa = {0};
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = SA_RESTART;
    const int signals[] = { SIGINT, SIGTERM, SIGHUP, SIGQUIT };
    for (size_t i = 0; i < sizeof(signals) / sizeof(signals[0]); i++) {
        if (sigaction(signals[i], &sa, NULL) < 0) return v_errno(errno);
    }
    return v_unit();
}
