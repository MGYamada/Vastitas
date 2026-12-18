/* The two measured arms link the same probes. Only the generated arm calls
   the private LLVM copy with the checked instructions and failure branches. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
#include "bridge.h"
int32_t generated_failure(void);
#endif

int32_t generated_once(void);
int32_t generated_reuse(uint32_t, uint64_t, uint8_t);
void bench_begin(uint32_t, uint64_t, uint8_t);
void bench_stop(void);
void bench_report(void);
void bench_c_run(uint32_t, uint64_t, uint8_t);

static uint64_t number(const char *arg, uint64_t limit) {
    char *end;
    unsigned long long value = strtoull(arg, &end, 10);
    if (!*arg || *end || value > limit) exit(2);
    return (uint64_t)value;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int failure = 0;
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
    failure = !strcmp(argv[1], "failure");
#endif
    if (!failure && strcmp(argv[1], "generated") && strcmp(argv[1], "c")) return 2;
    uint32_t scope = (uint32_t)number(argv[2], UINT32_MAX);
    uint64_t reps = number(argv[3], 1000000);
    uint8_t checking = (uint8_t)number(argv[4], 1);
    if (!reps) return 2;
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
    if (failure && (scope || reps != 1 || !checking)) return 2;
    source_workspace_mark(1);
#endif
    if (generated_once()) return 1;
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
    source_workspace_mark(2);
    source_workspace_mark(3);
#endif
    if (!strcmp(argv[1], "c")) {
        bench_c_run(scope, reps, checking);
    } else if (scope == 0) {
        bench_begin(0, reps, checking);
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
        if (failure) {
            if (generated_failure() != 1) return 1;
        } else
#endif
        {
            for (uint64_t i = 0; i < reps; i++) if (generated_once()) return 1;
        }
        bench_stop();
    } else if (generated_reuse(scope, reps, checking)) {
        return 1;
    }
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
    source_workspace_mark(4);
#endif
    bench_report();
#ifdef SOURCE_WORKSPACE_DIAGNOSTIC
    source_workspace_report();
#endif
    return 0;
}
