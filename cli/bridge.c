// Thin ownership and initialization boundary for the generated host calls.
// The public executable enters here from an initialized Lean main. Rust
// library tests can also call the host on their own worker threads.
#include "platform.h"
#include <pthread.h>

typedef struct { const uint8_t *ptr; size_t len; } VView;
typedef struct { const VView *ptr; size_t len; } VArray;
typedef struct { lean_object *const *ptr; size_t len; } VStrings;
typedef struct { VView canonical, path, kind; uint64_t dev, ino; } VInput;
typedef struct { const VInput *ptr; size_t len; } VInputs;
typedef struct {
    lean_object *owner;
    VView data, extra;
    uint64_t first, second;
    uint8_t failed;
} VReply;

extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_key_t threads;
static _Thread_local int entered;

void vhost_from_lean(void) { entered = 1; }
static void finish_thread(void *unused) { (void)unused; lean_finalize_thread(); }

static void start_host(void) {
    if (pthread_key_create(&threads, finish_thread)) abort();
    lean_object *r = initialize_cli_Host(1);
    if (lean_io_result_is_error(r)) {
        lean_io_result_show_error(r);
        abort();
    }
    lean_dec(r);
    lean_io_mark_end_initialization();
    // No tasks in library tests. Each thread owns its local Lean values.
}

static void v_enter(void) {
    if (entered) return;
    lean_initialize_thread();
    if (pthread_once(&once, start_host) || pthread_setspecific(threads, &threads)) abort();
    entered = 1;
}

static lean_obj_res v_copy(VView b) { return v_bytes(b.ptr, b.len); }

static lean_obj_res v_array(VArray a) {
    lean_object *items = lean_mk_empty_array_with_capacity(lean_box(a.len));
    for (size_t i = 0; i < a.len; i++) items = lean_array_push(items, v_copy(a.ptr[i]));
    return items;
}

// The generated Text constructor takes a validated Rust &str. Copy it
// while the current file buffer is live, preserving embedded NULs.
lean_obj_res v_text(VView s) {
    v_enter();
    return lean_mk_string_from_bytes_unchecked(s.len ? (const char *)s.ptr : "", s.len);
}

static lean_obj_res v_strings(VStrings a) {
    lean_object *items = lean_mk_empty_array_with_capacity(lean_box(a.len));
    for (size_t i = 0; i < a.len; i++) {
        lean_inc(a.ptr[i]); // The caller still owns its reference.
        items = lean_array_push(items, a.ptr[i]);
    }
    return items;
}

static lean_obj_res v_inputs(VInputs a) {
    lean_object *items = lean_mk_empty_array_with_capacity(lean_box(a.len));
    for (size_t i = 0; i < a.len; i++) {
        const VInput *f = &a.ptr[i];
        items = lean_array_push(items, vhost_protected(v_copy(f->canonical), v_copy(f->path),
                                                       v_copy(f->kind), f->dev, f->ino));
    }
    return items;
}

lean_obj_res vhost_borrow(size_t target, b_lean_obj_arg data, b_lean_obj_arg extra,
                          uint64_t first, uint64_t second) {
    VReply *out = (VReply *)target;
    out->data = (VView){lean_sarray_cptr(data), lean_sarray_size(data)};
    out->extra = (VView){lean_sarray_cptr(extra), lean_sarray_size(extra)};
    out->first = first;
    out->second = second;
    return lean_box(0);
}

// Read the fields in Lean. Rust borrows bytes, including up to 256 MiB
// of kernel stdout, without depending on Lean's layout or copying a reply.
static VReply v_finish(lean_obj_arg r) {
    VReply out = {0};
    out.failed = lean_io_result_is_error(r);
    lean_object *value = out.failed ? lean_io_result_get_error(r) : lean_io_result_get_value(r);
    lean_inc(value);
    lean_dec(r);
    out.owner = out.failed ? vhost_error(value) : value;
    lean_inc(out.owner);
    lean_dec(vhost_unpack(out.owner, (size_t)&out));
    return out;
}

void v_release(lean_obj_arg owner) { lean_dec(owner); }

// A synchronous pointer to the generated Rust adapter. Lean supplies the
// original input slice and both paths. No module or pointer outlives emit.
typedef void *(*VEmitter)(VView, VView, VView);

lean_obj_res vhost_object(size_t handle, size_t ptr, size_t len,
                         b_lean_obj_arg handoff, b_lean_obj_arg dest) {
    VEmitter emit = *(const VEmitter *)handle;
    VView file = {lean_sarray_cptr(handoff), lean_sarray_size(handoff)};
    VView output = {lean_sarray_cptr(dest), lean_sarray_size(dest)};
    return emit((VView){(const uint8_t *)ptr, len}, file, output);
}

void *v_object_result(VView message, uint8_t failed) {
    if (!failed) return v_unit();
    lean_object *s = lean_mk_string_from_bytes((const char *)message.ptr, message.len);
    return lean_io_result_mk_error(lean_mk_io_user_error(s));
}

#include "host_abi.h"
