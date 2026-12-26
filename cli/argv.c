// The entry of the compiler. Lake renames Lean's `main` in this unit. Unix
// paths may contain arbitrary non-NUL bytes, which Lean's arguments cannot.
#include <lean/lean.h>
#include <fcntl.h>
#include <signal.h>
#include <unistd.h>

static int count;
static char **args;

#undef main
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
    return items;
}
