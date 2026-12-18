// Primitive Unix operations missing from Init. Lean owns the policy.
#include "platform.h"
#include <signal.h>
#include <sys/stat.h>

lean_obj_res vhost_lossy(b_lean_obj_arg b) {
    return lean_mk_string_from_bytes((const char *)lean_sarray_cptr(b), lean_sarray_size(b));
}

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

lean_obj_res vhost_getenv(b_lean_obj_arg name) {
    const char *value = getenv(lean_string_cstr(name));
    return value ? v_some(v_path(value)) : lean_box(0);
}

lean_obj_res vhost_getcwd(void) { return owned_path(getcwd(NULL, 0)); }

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

lean_obj_res vhost_unlink(b_lean_obj_arg path, uint8_t dir) {
    V_PATH(p, path);
    if ((dir ? rmdir(p) : unlink(p)) < 0) return v_errno(errno);
    return v_unit();
}

// Only publish a number from the async signal handler. The supervisor runs
// in ordinary control flow and retains ownership of the child until wait.
static volatile sig_atomic_t received;
static void on_signal(int n) { received = n; }
uint32_t vhost_signal(void) { return (uint32_t)received; }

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
