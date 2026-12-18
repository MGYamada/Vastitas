// Transitional ABI between Lean's main and the Rust host. Unix paths may
// contain arbitrary non-NUL bytes. Keep argv alive until Lean returns.
#include <lean/lean.h>

static int count;
static char **args;

extern int vastitas_prepare_stdio(void);
extern int vastitas_lean_main(int, char **);
extern uint32_t vastitas_run(const char *, int, char **);

int main(int argc, char **argv) {
    if (vastitas_prepare_stdio() != 0) return 1;
    count = argc > 0 ? argc - 1 : 0;
    args = argv + (argc > 0);
    return vastitas_lean_main(argc, argv);
}

lean_obj_res vastitas_args(void) {
    lean_object *items = lean_mk_empty_array_with_capacity(lean_box(count));
    for (int i = 0; i < count; ++i) {
        size_t n = __builtin_strlen(args[i]);
        lean_object *bytes = lean_alloc_sarray(1, n, n);
        __builtin_memcpy(lean_sarray_cptr(bytes), args[i], n);
        items = lean_array_push(items, bytes);
    }
    return lean_io_result_mk_ok(items);
}

lean_obj_res vastitas_version(void) {
    return lean_io_result_mk_ok(lean_mk_string(VASTITAS_VERSION));
}

lean_obj_res vastitas_protocol(void) {
    return lean_io_result_mk_ok(lean_mk_string(VASTITAS_PROTOCOL));
}

lean_obj_res vastitas_execute(b_lean_obj_arg request) {
    uint32_t code = vastitas_run(lean_string_cstr(request), count, args);
    return lean_io_result_mk_ok(lean_box_uint32(code));
}
