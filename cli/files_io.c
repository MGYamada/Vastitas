// Unix calls for cli/Files.lean. The flags below implement the three open
// modes. In particular, do not block waiting for a writer on a named pipe.
#include "platform.h"
#include <fcntl.h>
#include <pwd.h>
#include <sys/file.h>
#include <sys/stat.h>

static lean_obj_res open_file(b_lean_obj_arg path, int flags) {
    V_PATH(p, path);
    int fd = open(p, flags | O_CLOEXEC, 0600);
    if (fd < 0) return v_errno(errno);
    return v_ok(lean_box_uint32(fd));
}

lean_obj_res vhost_open_read(b_lean_obj_arg path) {
    return open_file(path, O_RDONLY | O_NONBLOCK);
}

lean_obj_res vhost_create_new(b_lean_obj_arg path) {
    return open_file(path, O_WRONLY | O_CREAT | O_EXCL);
}

lean_obj_res vhost_create(b_lean_obj_arg path) {
    return open_file(path, O_WRONLY | O_CREAT | O_TRUNC);
}

lean_obj_res vhost_open_update(b_lean_obj_arg path) {
    return open_file(path, O_RDWR);
}

#ifdef VASTITAS_TEST_PROBES
// The account home of one test thread, with a proof slot of its own. An empty
// path stands for a user without an account entry.
static _Thread_local char *test_home;
lean_obj_res vhost_test_home(b_lean_obj_arg path) {
    test_home = v_probe(test_home, path);
    return lean_box(0);
}
#endif

static lean_obj_res missing_account(void) {
    char text[64];
    snprintf(text, sizeof(text), "user ID %lu has no account entry", (unsigned long)getuid());
    return v_error(text);
}

// The account directory is independent of HOME, TMPDIR and the worktree.
lean_obj_res vhost_account_home(void) {
#ifdef VASTITAS_TEST_PROBES
    if (test_home) return *test_home ? v_ok(v_path(test_home)) : missing_account();
#endif
    struct passwd entry, *result;
    for (size_t n = 4096; n <= 1024 * 1024; n *= 2) {
        char *buf = malloc(n);
        if (!buf) return v_errno(ENOMEM);
        int rc = getpwuid_r(getuid(), &entry, buf, n, &result);
        if (rc == ERANGE) {
            free(buf);
            continue;
        }
        // Some systems report a missing entry as an error instead of no result.
        lean_obj_res home = rc == ENOENT || rc == ESRCH || (!rc && !result) ? missing_account() :
            rc ? v_errno(rc) :
            entry.pw_dir && entry.pw_dir[0] == '/' ? v_ok(v_path(entry.pw_dir)) :
            v_error("the account entry has no absolute home directory");
        free(buf);
        return home;
    }
    return v_errno(ERANGE);
}

lean_obj_res vhost_mkdir(b_lean_obj_arg path) {
    V_PATH(p, path);
    if (mkdir(p, 0700) < 0) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_open_lock_dir(b_lean_obj_arg path) {
    V_PATH(p, path);
    if (mkdir(p, 0700) < 0 && errno != EEXIST) return v_errno(errno);
    return open_file(path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
}

lean_obj_res vhost_open_lock(uint32_t dir, b_lean_obj_arg path) {
    V_PATH(p, path);
    int fd = openat(dir, p, O_RDWR | O_CREAT | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC, 0600);
    if (fd < 0) return v_errno(errno);
    return v_ok(lean_box_uint32(fd));
}

uint32_t vhost_getuid(void) { return getuid(); }

lean_obj_res vhost_try_lock(uint32_t fd) {
    if (flock(fd, LOCK_EX | LOCK_NB) == 0) return v_ok(lean_box(1));
    if (errno == EWOULDBLOCK || errno == EINTR) return v_ok(lean_box(0));
    return v_errno(errno);
}

// One write has at most 64 MiB, so that a signal can stop a long output.
lean_obj_res vhost_write_memory(uint32_t fd, size_t data, size_t size, size_t start) {
    if (start >= size) return v_errno(EINVAL);
    size_t n = size - start, most = 64 * 1024 * 1024;
    ssize_t wrote = write(fd, (const uint8_t *)data + start, n > most ? most : n);
    if (wrote == 0) return v_errno(EIO);
    if (wrote < 0 && errno != EINTR) return v_errno(errno);
    return v_ok(lean_box_usize(wrote > 0 ? start + wrote : start));
}

lean_obj_res vhost_write(uint32_t fd, b_lean_obj_arg bytes, size_t start) {
    return vhost_write_memory(fd, (size_t)lean_sarray_cptr(bytes), lean_sarray_size(bytes), start);
}

lean_obj_res vhost_stage(b_lean_obj_arg path) {
    V_PATH(name, path);
    char *buf = strdup(name);
    if (!buf) return v_errno(ENOMEM);
#ifdef __linux__
    int fd = mkostemps(buf, 4, O_CLOEXEC);
#else
    int fd = mkstemps(buf, 4);
    if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) {
        int err = errno;
        close(fd);
        unlink(buf);
        errno = err;
        fd = -1;
    }
#endif
    int err = errno;
    lean_object *result = fd < 0 ? v_errno(err) : v_ok(vhost_staging(v_path(buf), fd));
    free(buf);
    return result;
}

lean_obj_res vhost_chmod(uint32_t fd, uint32_t mode) {
    if (fchmod(fd, mode) < 0) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_sync(uint32_t fd) {
    if (fsync(fd) < 0) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_rename(b_lean_obj_arg source, b_lean_obj_arg target) {
    V_PATH(src, source);
    V_PATH(dst, target);
    if (rename(src, dst) < 0) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_truncate(uint32_t fd, uint64_t size) {
    if (ftruncate(fd, (off_t)size) < 0) return v_errno(errno);
    return v_unit();
}

lean_obj_res vhost_link(b_lean_obj_arg source, b_lean_obj_arg target) {
    V_PATH(src, source);
    V_PATH(dst, target);
    if (link(src, dst) < 0) return v_errno(errno);
    return v_unit();
}
