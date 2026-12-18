// POSIX ABI for the Lean host. No file-name conversion through Unicode.
#pragma once

#include <lean/lean.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static inline lean_obj_res v_ok(lean_obj_arg x) { return lean_io_result_mk_ok(x); }
static inline lean_obj_res v_unit(void) { return v_ok(lean_box(0)); }
static inline lean_obj_res v_some(lean_obj_arg obj) {
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, obj);
    return some;
}

static inline lean_obj_res v_error(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static inline lean_obj_res v_errno(int number) {
    char message[512];
    snprintf(message, sizeof(message), "%s (os error %d)", strerror(number), number);
    return v_error(message);
}

static inline lean_obj_res v_bytes(const void *data, size_t length) {
    lean_object *value = lean_alloc_sarray(1, length, length);
    if (length) memcpy(lean_sarray_cptr(value), data, length);
    return value;
}

static inline lean_obj_res v_path(const char *s) { return v_bytes(s, strlen(s)); }

// The Lean wrappers append exactly one sentinel. Check it before every use.
static inline const char *v_cstr(b_lean_obj_arg path) {
    size_t n = lean_sarray_size(path);
    const char *s = (const char *)lean_sarray_cptr(path);
    return n && s[n - 1] == 0 && !memchr(s, 0, n - 1) ? s : NULL;
}

#define V_PATH(name, obj) \
    const char *name = v_cstr(obj); \
    if (!name) return v_errno(EINVAL)
