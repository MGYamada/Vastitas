/* Run a program and print the peak resident bytes of its process. On Linux the
 * peak of a process starts with the memory of the process that forked it, so
 * the large interpreter that times the programs cannot take this number. This
 * launcher is small, and it drops the output of the program. */
#define _XOPEN_SOURCE 700
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const pid_t child = fork();
    if (child < 0) return 3;
    if (child == 0) {
        const int sink = open("/dev/null", O_WRONLY);
        if (sink < 0 || dup2(sink, STDOUT_FILENO) < 0 || dup2(sink, STDERR_FILENO) < 0) _exit(126);
        execv(argv[1], argv + 1);
        _exit(127);
    }
    int status;
    struct rusage usage;
    if (wait4(child, &status, 0, &usage) != child || !WIFEXITED(status)) return 3;
#ifdef __APPLE__
    printf("%ld\n", usage.ru_maxrss);
#else
    printf("%ld\n", usage.ru_maxrss * 1024);
#endif
    return WEXITSTATUS(status);
}
