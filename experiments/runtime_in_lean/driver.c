/* Check, count and time the three candidates on the same regions.
 * usage: driver count | driver time ROUNDS NANOSECONDS */
#define _POSIX_C_SOURCE 200809L
#include "arms.h"
#include "storage.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Ordinary(uint8_t builtin);

typedef enum { COPY, TRANSPOSE, PRODUCT, VIEW, NAT, NAT_SEPARATE } Kind;
typedef struct {
    const char *name;
    Kind kind;
    uint64_t n, source_gap, target_gap;
} Case;
static const Case cases[] = {
    {"copy-contiguous", COPY, 8, 0, 0}, {"copy-contiguous", COPY, 64, 0, 0}, {"copy-contiguous", COPY, 512, 0, 0},
    {"copy-padded", COPY, 8, 3, 5}, {"copy-padded", COPY, 64, 3, 5}, {"copy-padded", COPY, 512, 3, 5},
    {"copy-transposed", TRANSPOSE, 8, 3, 5}, {"copy-transposed", TRANSPOSE, 64, 3, 5},
    {"copy-transposed", TRANSPOSE, 512, 3, 5},
    {"product", PRODUCT, 4, 0, 0}, {"product", PRODUCT, 32, 0, 0}, {"product", PRODUCT, 256, 0, 0},
    {"view", VIEW, 1024, 0, 0}, {"nat-add-separate", NAT_SEPARATE, 1024, 0, 0},
    {"nat-add-small", NAT, 1024, 0, 0}, {"nat-add-large", NAT, 1024, 1, 0},
};
enum { CASES = sizeof(cases) / sizeof(*cases), C = 0, DIRECT, ORDINARY, BLOCKS, CONTROL, ARMS, VIEWS = 1024 };
static const char *const arms[ARMS] = {"c", "direct", "ordinary", "blocks", "control"};
static const double untouched = -7;

/* The regions of a case. An arm writes to `target` and, for a product, first
 * to `scratch`. `blocks` has a ByteArray of its own on each side. */
typedef struct {
    lean_object *left, *right, *scratch, *target, *left_bytes, *target_bytes, *a, *b;
    uint64_t (*views)[5];
    uint64_t size, sink;
} State;

static void require(int condition, const char *what, const Case *c, int arm) {
    if (condition) return;
    fprintf(stderr, "%s %s %llu: %s\n", arms[arm], c->name, (unsigned long long)c->n, what);
    exit(1);
}

static int is_addition(const Case *c) {
    return c->kind == NAT || c->kind == NAT_SEPARATE;
}

static int has_arm(const Case *c, int arm) {
    if (arm == CONTROL) return is_addition(c);
    return arm != BLOCKS || c->kind == COPY;
}
static double *data(lean_object *array) { return (double *)lean_sarray_cptr(array); }

static lean_object *region(uint64_t elements, unsigned width) {
    lean_object *array = lean_alloc_sarray(width, elements * 8 / width, elements * 8 / width);
    if (!array) abort();
    return array;
}

static uint64_t next(uint64_t *random) {
    *random ^= *random << 13;
    *random ^= *random >> 7;
    return *random ^= *random << 17;
}

static State prepare(const Case *c) {
    State s = {0};
    if (is_addition(c)) {
        s.a = lean_cstr_to_nat(c->source_gap ? "1267650600228229401496703205376" : "123456789");
        s.b = lean_cstr_to_nat(c->source_gap ? "1267650600228229401496703205377" : "987654321");
        return s;
    }
    if (c->kind == VIEW) {
        /* Three in four views are valid. Others break one rule each. */
        static const uint64_t capacity = 1 << 20;
        s.views = malloc(VIEWS * sizeof(*s.views));
        if (!s.views) abort();
        uint64_t random = 88172645463325252u;
        for (int i = 0; i < VIEWS; ++i) {
            const uint64_t rows = next(&random) % 64, columns = next(&random) % 64, leading = rows + 1 + next(&random) % 8;
            const uint64_t view[5] = {capacity, next(&random) % 1024 * 8, rows, columns, leading};
            memcpy(s.views[i], view, sizeof(view));
            if (i % 4 == 3) {
                static const uint64_t large = INT32_MAX;
                static const uint64_t broken[8][5] = {
                    {capacity, 4097, 1, 1, 1}, {capacity, capacity + 1, 1, 1, 1}, {capacity, 0, 65, 1, 64},
                    {capacity, 0, 0, 0, 0}, {capacity, 0, 1, large + 1, 1}, {capacity, 0, large, large, large},
                    {capacity, 0, 1, large, large}, {capacity, capacity - 8, 1, 2, 1}};
                memcpy(s.views[i], broken[i / 4 % 8], sizeof(view));
            }
        }
        return s;
    }
    s.size = c->n * (c->n + c->source_gap + c->target_gap);
    s.left = region(s.size, 8);
    s.right = region(s.size, 8);
    s.scratch = region(s.size, 8);
    s.target = region(s.size, 8);
    s.left_bytes = region(s.size, 1);
    s.target_bytes = region(s.size, 1);
    for (uint64_t i = 0; i < s.size; ++i) {
        data(s.left)[i] = data(s.left_bytes)[i] = (double)(i % 1021);
        data(s.right)[i] = (double)(i % 13);
        data(s.scratch)[i] = data(s.target)[i] = data(s.target_bytes)[i] = untouched;
    }
    return s;
}

static void discard(State *s) {
    lean_object *const objects[] = {s->left, s->right, s->scratch, s->target, s->left_bytes, s->target_bytes, s->a, s->b};
    for (size_t i = 0; i < sizeof(objects) / sizeof(*objects); ++i)
        if (objects[i]) lean_dec(objects[i]);
    free(s->views);
}

/* All addition slots use one call site. Only the ordinary function owns
 * arguments. Its adapter supplies them on each iteration. */
typedef lean_obj_res (*Add)(b_lean_obj_arg, b_lean_obj_arg);

static lean_obj_res ordinary_borrowed(b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_inc(a);
    lean_inc(b);
    return ordinary_nat_add(a, b);
}

static Add addition(const Case *c, int arm) {
    switch (arm) {
        case C: case CONTROL: return vastitas_nat_add_v1;
        case DIRECT: return c->kind == NAT_SEPARATE ? separate_nat_add : direct_nat_add;
        case ORDINARY: return ordinary_borrowed;
        default: abort();
    }
}

/* One compiled loop for all slots, including the second timing of C.
 * measure.py checks the indirect call in the optimized machine code. */
__attribute__((noinline))
static uint64_t add_many(Add add, lean_object *a, lean_object *b, uint64_t calls) {
    uint64_t sink = 0;
    for (uint64_t i = 0; i < calls; ++i) {
        lean_object *sum = add(a, b);
        sink += lean_is_scalar(sum) ? lean_unbox(sum) : 1;
        lean_dec(sum);
    }
    return sink;
}

/* The caller of an ordinary function gives away a reference to each source. */
static void execute(const Case *c, State *s, int arm, uint64_t repetitions) {
    const uint64_t n = c->n, ls = n + c->source_gap, lt = n + c->target_gap;
    for (uint64_t r = 0; r < repetitions; ++r) switch (c->kind) {
        case COPY:
            if (arm == C) c_copy(data(s->left), data(s->target), n, n, ls, lt);
            else if (arm == DIRECT) direct_copy(data(s->left), data(s->target), n, n, ls, lt);
            else if (arm == ORDINARY) lean_inc(s->left), s->target = ordinary_copy(s->left, s->target, n, n, ls, lt);
            else lean_inc(s->left_bytes), s->target_bytes = ordinary_blocks(s->left_bytes, s->target_bytes, n, n, ls, lt);
            break;
        case TRANSPOSE:
            if (arm == C) c_transpose(data(s->left), data(s->target), n, n, ls, lt);
            else if (arm == DIRECT) direct_transpose(data(s->left), data(s->target), n, n, ls, lt);
            else lean_inc(s->left), s->target = ordinary_transpose(s->left, s->target, n, n, ls, lt);
            break;
        case PRODUCT:
            if (arm == C) {
                c_transpose(data(s->left), data(s->scratch), n, n, n, n);
                c_multiply(data(s->scratch), data(s->right), data(s->target), n);
            } else if (arm == DIRECT) {
                direct_transpose(data(s->left), data(s->scratch), n, n, n, n);
                direct_multiply(data(s->scratch), data(s->right), data(s->target), n);
            } else {
                lean_inc(s->left);
                lean_inc(s->right);
                lean_object *both = ordinary_product(s->left, s->right, s->scratch, s->target, n);
                s->scratch = lean_ctor_get(both, 0);
                s->target = lean_ctor_get(both, 1);
                lean_inc(s->scratch);
                lean_inc(s->target);
                lean_dec(both);
            }
            break;
        case VIEW:
            for (int i = 0; i < VIEWS; ++i) {
                const uint64_t *v = s->views[i];
                s->sink += arm == C ? c_view(v[0], v[1], v[2], v[3], v[4])
                    : arm == DIRECT ? direct_view(v[0], v[1], v[2], v[3], v[4])
                                    : ordinary_view(v[0], v[1], v[2], v[3], v[4]);
            }
            break;
        case NAT: case NAT_SEPARATE: abort(); /* timed separately */
        }
}

/* Run an arm once and compare every element with its definition. */
static void check(const Case *c, int arm) {
    State s = prepare(c);
    lean_object *const target = arm == BLOCKS ? s.target_bytes : s.target, *const scratch = s.scratch;
    const uint64_t n = c->n, ls = n + c->source_gap, lt = n + c->target_gap;
    if (is_addition(c)) {
        lean_object *expected = lean_nat_add(s.a, s.b), *sum;
        const Add add = addition(c, arm);
        sum = add(s.a, s.b);
        require(lean_nat_eq(sum, expected), "wrong sum", c, arm);
        lean_dec(sum);
        lean_dec(expected);
        /* The largest number without an object, and the next one. */
        lean_object *top = lean_box(LEAN_MAX_SMALL_NAT), *one = lean_box(1), *zero = lean_box(0);
        for (int i = 0; i < 3; ++i) {
            lean_object *b = i == 0 ? zero : i == 1 ? one : top;
            sum = add(top, b);
            require(lean_is_scalar(sum) == !i, "wrong representation", c, arm);
            expected = lean_nat_add(top, b);
            require(lean_nat_eq(sum, expected), "wrong sum at the limit", c, arm);
            lean_dec(sum);
            lean_dec(expected);
        }
        /* A single heap operand must take the slow path in either position. */
        lean_object *big = lean_nat_add(top, one);
        for (int i = 0; i < 2; ++i) {
            sum = i ? add(big, one) : add(one, big);
            expected = lean_nat_add(big, one);
            require(lean_nat_eq(sum, expected), "wrong mixed sum", c, arm);
            lean_dec(sum);
            lean_dec(expected);
        }
        lean_dec(big);
    } else if (c->kind == VIEW) {
        /* The runtime of the product decides the same. */
        VStorageArena *arena = vstorage_new(1 << 20);
        require(arena && vstorage_allocate(arena, 0, VS_F64, (1 << 20) / 8) == VS_OK, "no arena", c, arm);
        for (int i = 0; i < VIEWS; ++i) {
            const uint64_t *v = s.views[i];
            VStorageDense dense;
            const uint32_t expected = vstorage_prepare_dense(arena, 0, (VStorageLayout){v[1], v[2], v[3], v[4], 0}, &dense);
            const uint32_t status = arm == C ? c_view(v[0], v[1], v[2], v[3], v[4])
                : arm == DIRECT ? direct_view(v[0], v[1], v[2], v[3], v[4]) : ordinary_view(v[0], v[1], v[2], v[3], v[4]);
            require(status == expected, "another status than the runtime", c, arm);
        }
        vstorage_delete(arena);
    } else {
        execute(c, &s, arm, 1);
        const double *in = data(s.left), *out = data(arm == BLOCKS ? s.target_bytes : s.target);
        require((arm == BLOCKS ? s.target_bytes : s.target) == target && s.scratch == scratch, "a region moved", c, arm);
        if (c->kind == PRODUCT) {
            for (uint64_t j = 0; j < n; ++j) for (uint64_t i = 0; i < n; ++i) {
                double sum = 0;
                for (uint64_t k = 0; k < n; ++k) sum += in[i * n + k] * data(s.right)[j * n + k];
                /* Every partial sum is an integer below 2^53. */
                require(out[j * n + i] == sum, "wrong product", c, arm);
            }
        } else {
            for (uint64_t at = 0; at < s.size; ++at) {
                const uint64_t i = at % lt, j = at / lt;
                const double expected = i >= n || j >= n ? untouched : c->kind == COPY ? in[j * ls + i] : in[i * ls + j];
                require(out[at] == expected, "wrong element", c, arm);
            }
        }
    }
    discard(&s);
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static uint64_t timed(const Case *c, State *s, int arm, uint64_t repetitions) {
    if (is_addition(c)) {
        Add add = addition(c, arm);
        const uint64_t calls = c->n * repetitions;
        const uint64_t start = now();
        s->sink += add_many(add, s->a, s->b, calls);
        return now() - start;
    }
    const uint64_t start = now();
    execute(c, s, arm, repetitions);
    return now() - start;
}

static void measure(const Case *c, int rounds, uint64_t least) {
    State s = prepare(c);
    int order[ARMS], count = 0;
    for (int arm = 0; arm < ARMS; ++arm) if (has_arm(c, arm)) order[count++] = arm;
    uint64_t repetitions = 1;
    if (is_addition(c) && least > 1) least *= 5;
    while (timed(c, &s, C, repetitions) < least) repetitions *= 2;
    for (int i = 0; i < count; ++i) timed(c, &s, order[i], repetitions);
    const uint64_t calls = repetitions * (c->kind == VIEW ? VIEWS : is_addition(c) ? c->n : 1);
    /* Counterbalance inside every addition sample. The four forward
     * orders put each slot in every position and after each other slot
     * once. Pair each order with its reverse, then rotate the first slot
     * in the next round. The two calls of C remain independent. */
    static const int offsets[] = {0, 1, 3, 2};
    const int batches = is_addition(c) && rounds > 1 ? 8 : 1;
    int positions[8][4] = {{0}};
    printf("{\"case\":\"%s\",\"n\":%llu,\"calls\":%llu", c->name, (unsigned long long)c->n,
           (unsigned long long)(calls * batches));
    if (batches > 1) {
        require(count == 4, "expected four addition slots", c, C);
        printf(",\"orders\":[");
        for (int batch = 0; batch < batches; ++batch) {
            printf("%s[", batch ? "," : "");
            for (int k = 0; k < count; ++k) {
                int pos = (batch / 2 + offsets[batch % 2 ? 3 - k : k]) % count;
                positions[batch][k] = pos;
                printf("%s\"%s\"", k ? "," : "", arms[order[pos]]);
            }
            printf("]");
        }
        printf("]");
    }
    printf(",\"nanoseconds\":[");
    for (int round = 0; round < rounds; ++round) {
        uint64_t times[ARMS] = {0};
        for (int batch = 0; batch < batches; ++batch) {
            for (int k = 0; k < count; ++k) {
                int pos = batches > 1 ? positions[batch][k] : (round / count % 2 ? count - 1 - k : k);
                int arm = order[(round + pos) % count];
                times[arm] += timed(c, &s, arm, repetitions);
            }
        }
        printf("%s{", round ? "," : "");
        for (int arm = 0, first = 1; arm < ARMS; ++arm) if (has_arm(c, arm)) {
            printf("%s\"%s\":%llu", first ? "" : ",", arms[arm], (unsigned long long)times[arm]);
            first = 0;
        }
        printf("}");
    }
    printf("],\"sink\":%llu}\n", (unsigned long long)s.sink);
    discard(&s);
}

#ifdef COUNTED
/* The events of one call. With `shared`, the caller holds a second reference
 * to the region that the call writes. */
static void count(const Case *c, int arm, int shared) {
    State s = prepare(c);
    lean_object *const target = arm == BLOCKS ? s.target_bytes : s.target;
    if (shared) lean_inc(target);
    counts = (Counts){0};
    if (is_addition(c)) s.sink = add_many(addition(c, arm), s.a, s.b, c->n);
    else execute(c, &s, arm, 1);
    const Counts seen = counts;
    const int moved = (arm == BLOCKS ? s.target_bytes : s.target) != target;
    printf("{\"case\":\"%s\",\"n\":%llu,\"arm\":\"%s\",\"shared\":%s,\"checks\":%llu,\"retains\":%llu,"
           "\"releases\":%llu,\"allocations\":%llu,\"copies\":%llu,\"moved\":%s}\n",
           c->name, (unsigned long long)c->n, arms[arm], shared ? "true" : "false", (unsigned long long)seen.checks,
           (unsigned long long)seen.retains, (unsigned long long)seen.releases, (unsigned long long)seen.allocations,
           (unsigned long long)seen.copies, moved ? "true" : "false");
    if (shared) lean_dec(target);
    discard(&s);
}
#endif

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    lean_object *result = initialize_Ordinary(1);
    if (!lean_io_result_is_ok(result)) return 1;
    lean_dec_ref(result);
    lean_io_mark_end_initialization();
    for (size_t i = 0; i < CASES; ++i)
        for (int arm = 0; arm < ARMS; ++arm) if (has_arm(&cases[i], arm)) check(&cases[i], arm);
#ifdef COUNTED
    if (argc == 2 && !strcmp(argv[1], "count")) {
        for (size_t i = 0; i < CASES; ++i)
            for (int arm = ORDINARY; arm < CONTROL; ++arm) if (has_arm(&cases[i], arm)) {
                count(&cases[i], arm, 0);
                if (cases[i].kind == COPY || cases[i].kind == TRANSPOSE) count(&cases[i], arm, 1);
            }
        return 0;
    }
#endif
    if (argc != 4 || strcmp(argv[1], "time")) return 2;
    for (size_t i = 0; i < CASES; ++i) measure(&cases[i], atoi(argv[2]), strtoull(argv[3], NULL, 10));
    return 0;
}
