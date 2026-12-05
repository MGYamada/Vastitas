#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern lean_obj_res vq_exact(b_lean_obj_arg, b_lean_obj_arg);
extern void vastitas_initialize_v1(void);

static const struct {
    const char *natural;
    const char *divisor;
    const char *expected;
} cases[] = {
    {"0", "3", "0"},
    {"4", "7", "0"},
    {"5", "0", "0"},
    {"97", "7", "26"},
    {"97", "-7", "-26"},
    {"340282366920938463463374607431768211457", "2", "340282366920938463463374607431768211452"},
    {"340282366920938463463374607431768211457", "-2", "-340282366920938463463374607431768211452"},
    {"340282366920938463463374607431768211457", "340282366920938463463374607431768211456", "0"},
    {"340282366920938463463374607431768211457", "0", "0"},
};

struct input { lean_obj_res natural, divisor; };

static uint64_t now_ns(void) {
    struct timespec stamp;
    if (clock_gettime(CLOCK_MONOTONIC, &stamp) != 0) exit(1);
    return (uint64_t)stamp.tv_sec * UINT64_C(1000000000) + (uint64_t)stamp.tv_nsec;
}

static struct input create_input(size_t i) {
    size_t which = i % (sizeof(cases) / sizeof(cases[0]));
    return (struct input){lean_cstr_to_nat(cases[which].natural), lean_cstr_to_int(cases[which].divisor)};
}

static void release_input(struct input input) {
    lean_dec(input.divisor);
    lean_dec(input.natural);
}

static int verify_cases(void) {
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        struct input input = create_input(i);
        lean_obj_res expected = lean_cstr_to_int(cases[i].expected);
        lean_obj_res actual = vq_exact(input.natural, input.divisor);
        int matches = lean_int_dec_eq(expected, actual);
        lean_dec(actual);
        lean_dec(expected);
        release_input(input);
        if (!matches) {
            fprintf(stderr, "result differs for case %zu\n", i);
            return 1;
        }
    }
    return 0;
}

static struct input *prepare(size_t count) {
    struct input *inputs = malloc(count * sizeof(*inputs));
    if (inputs == NULL) exit(1);
    for (size_t i = 0; i < count; ++i) inputs[i] = create_input(i);
    return inputs;
}

static void release_inputs(struct input *inputs, size_t count) {
    for (size_t i = 0; i < count; ++i) release_input(inputs[i]);
    free(inputs);
}

int main(int argc, char **argv) {
    vastitas_initialize_v1();
    if (argc == 1) return verify_cases();
    if (argc != 4) return 2;
    unsigned long count = strtoul(argv[1], NULL, 10);
    unsigned long repeats = strtoul(argv[2], NULL, 10);
    int full = strcmp(argv[3], "full") == 0;
    if (count == 0 || count > (1u << 18) || repeats == 0 ||
        repeats > (1u << 22) / count || (!full && strcmp(argv[3], "prepared") != 0)) return 2;
    struct input *inputs = full ? NULL : prepare(count);
    uint64_t heap_results = 0;
    uint64_t start = now_ns();
    for (unsigned long r = 0; r < repeats; ++r) {
        if (full) inputs = prepare(count);
        for (size_t i = 0; i < count; ++i) {
            lean_obj_res result = vq_exact(inputs[i].natural, inputs[i].divisor);
            heap_results += !lean_is_scalar(result);
            lean_dec(result);
        }
        if (full) release_inputs(inputs, count);
    }
    uint64_t elapsed = now_ns() - start;
    if (!full) release_inputs(inputs, count);
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, heap_results);
    return 0;
}
