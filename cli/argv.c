// Transitional ABI between Lean's main and the Rust host. Unix paths may
// contain arbitrary non-NUL bytes. Keep argv alive until Lean returns.
#include <lean/lean.h>
#include <fcntl.h>
#include <signal.h>
#include <unistd.h>

static int count;
static char **args;

extern void vhost_from_lean(void);
extern int vastitas_lean_main(int, char **);
extern uint32_t vastitas_run(const char *, int, char **);

int main(int argc, char **argv) {
    // Before the runtime opens a file, reserve any inherited closed streams.
    // open returns the lowest free descriptor in this single-threaded entry.
    for (int fd = STDIN_FILENO; fd <= STDERR_FILENO; fd++) {
        if (fcntl(fd, F_GETFD) == -1 && open("/dev/null", O_RDWR) != fd) return 1;
    }
    // Closed pipes must report write errors. Auto-reaping a child would
    // allow its process group number to be reused during cleanup.
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR || signal(SIGCHLD, SIG_DFL) == SIG_ERR) return 1;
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
    vhost_from_lean();
    uint32_t code = vastitas_run(lean_string_cstr(request), count, args);
    return lean_io_result_mk_ok(lean_box_uint32(code));
}
