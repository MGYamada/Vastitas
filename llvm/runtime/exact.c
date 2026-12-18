/* Boxed integer and pair ABI. Arithmetic returns an owned object. Predicates borrow both inputs and return 0 or 1 as a C uint32_t. */
#include <lean/lean.h>

lean_obj_res vastitas_nat_decimal_v1(const char *digits) { return lean_cstr_to_nat(digits); }
lean_obj_res vastitas_int_decimal_v1(const char *digits) { return lean_cstr_to_int(digits); }
void vastitas_retain_v1(b_lean_obj_arg value) { lean_inc(value); }
void vastitas_release_v1(lean_obj_arg value) { lean_dec(value); }

lean_obj_res vastitas_nat_add_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_add(a, b); }
lean_obj_res vastitas_nat_sub_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_sub(a, b); }
lean_obj_res vastitas_nat_mul_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_mul(a, b); }
lean_obj_res vastitas_nat_div_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_div(a, b); }
lean_obj_res vastitas_int_add_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_add(a, b); }
lean_obj_res vastitas_int_sub_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_sub(a, b); }
lean_obj_res vastitas_int_mul_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_mul(a, b); }
lean_obj_res vastitas_int_div_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_ediv(a, b); }
lean_obj_res vastitas_int_neg_v1(b_lean_obj_arg a) { return lean_int_neg(a); }

uint32_t vastitas_nat_eq_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_dec_eq(a, b); }
uint32_t vastitas_nat_ne_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return !lean_nat_dec_eq(a, b); }
uint32_t vastitas_nat_lt_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_dec_lt(a, b); }
uint32_t vastitas_nat_le_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_dec_le(a, b); }
uint32_t vastitas_nat_gt_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_dec_lt(b, a); }
uint32_t vastitas_nat_ge_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_dec_le(b, a); }

uint32_t vastitas_int_eq_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_dec_eq(a, b); }
uint32_t vastitas_int_ne_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return !lean_int_dec_eq(a, b); }
uint32_t vastitas_int_lt_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_dec_lt(a, b); }
uint32_t vastitas_int_le_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_dec_le(a, b); }
uint32_t vastitas_int_gt_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_dec_lt(b, a); }
uint32_t vastitas_int_ge_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_int_dec_le(b, a); }

lean_obj_res vastitas_nat_to_int_v1(b_lean_obj_arg a) {
    /* lean_nat_to_int consumes one reference, including for a heap Nat. */
    lean_inc(a);
    return lean_nat_to_int(a);
}

lean_obj_res vastitas_nat_int_div_v1(b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_obj_res numerator = vastitas_nat_to_int_v1(a);
    lean_obj_res quotient = lean_int_ediv(numerator, b);
    lean_dec(numerator);
    return quotient;
}

lean_obj_res vastitas_int_nat_div_v1(b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_obj_res denominator = vastitas_nat_to_int_v1(b);
    lean_obj_res quotient = lean_int_ediv(a, denominator);
    lean_dec(denominator);
    return quotient;
}

/* Each field owns a reference, including when both fields alias one input. */
static lean_obj_res make_pair(b_lean_obj_arg a, b_lean_obj_arg b) {
    lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
    lean_inc(a);
    lean_ctor_set(pair, 0, a);
    lean_inc(b);
    lean_ctor_set(pair, 1, b);
    return pair;
}

static lean_obj_res pair_field(b_lean_obj_arg pair, unsigned index) {
    b_lean_obj_res value = lean_ctor_get(pair, index);
    lean_inc(value);
    return value;
}

lean_obj_res vastitas_nat_pair_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return make_pair(a, b); }
lean_obj_res vastitas_int_pair_v1(b_lean_obj_arg a, b_lean_obj_arg b) { return make_pair(a, b); }
lean_obj_res vastitas_nat_pair_first_v1(b_lean_obj_arg p) { return pair_field(p, 0); }
lean_obj_res vastitas_nat_pair_second_v1(b_lean_obj_arg p) { return pair_field(p, 1); }
lean_obj_res vastitas_int_pair_first_v1(b_lean_obj_arg p) { return pair_field(p, 0); }
lean_obj_res vastitas_int_pair_second_v1(b_lean_obj_arg p) { return pair_field(p, 1); }

/* This hosted entry calls boxed runtime primitives. It has no generated
   Lean modules or IO initializers. This is the pinned generated-C declaration. */
extern void lean_initialize_runtime_module(void);
void vastitas_initialize_v1(void) {
    lean_initialize_runtime_module();
    lean_io_mark_end_initialization();
}

/* Consume the entry's owned Int. Euclidean remainder is an immediate in [0,255]. */
uint32_t vastitas_exit_status_v1(lean_obj_arg value) {
    lean_obj_res low = lean_int_emod(value, lean_int_to_int(256));
    uint32_t status = (uint32_t)lean_unbox(low);
    lean_dec(low);
    lean_dec(value);
    return status;
}

/* leanc ships a freestanding include tree. Both supported hosts use the
   LP64 POSIX write ABI. Keep stdout and stderr ordered even when redirected. */
extern ptrdiff_t write(int, const void *, size_t);
extern LEAN_NORETURN void _Exit(int);

static void write_bytes(int fd, const char *bytes, size_t length) {
    while (length) {
        ptrdiff_t sent = write(fd, bytes, length);
        if (sent <= 0) _Exit(1);
        bytes += sent;
        length -= (size_t)sent;
    }
}

/* Borrow the integer, consuming only the working magnitude. The flow
   checker bounds each executed number to 4096 bits (1234 decimal digits).
   Build backward in groups of nine digits. The common scalar path needs
   neither a heap buffer nor a big-integer conversion. */
static char *digits(char *end, char *begin, b_lean_obj_arg value, bool natural) {
    bool negative = !natural && lean_int_lt(value, lean_box(0));
    if (natural) lean_inc(value);
    lean_object *n = natural ? value : lean_nat_abs(value);
    while (!lean_is_scalar(n)) {
        lean_object *remainder = lean_nat_mod(n, lean_box(1000000000));
        size_t group = lean_unbox(remainder);
        lean_dec(remainder);
        lean_object *next = lean_nat_div(n, lean_box(1000000000));
        lean_dec(n);
        n = next;
        if (end - begin < 9) _Exit(1);
        for (unsigned j = 0; j < 9; ++j) {
            *--end = (char)('0' + group % 10);
            group /= 10;
        }
    }
    size_t top = lean_unbox(n);
    do {
        if (end == begin) _Exit(1);
        *--end = (char)('0' + top % 10);
        top /= 10;
    } while (top);
    if (negative) {
        if (end == begin) _Exit(1);
        *--end = '-';
    }
    return end;
}

/* The tags and arguments match ExactFlow.outputCall. Labels are byte
   sequences, including any embedded NUL. Neither pair field is consumed. */
void vastitas_print_v1(const char *label, uint64_t length, uint32_t tag,
                       b_lean_obj_arg value, uint32_t scalar) {
    int fd = label ? 2 : 1;
    if (label) write_bytes(fd, label, length);
    char buffer[2 * (1234 + 1) + 8]; /* signs, pair punctuation, " = ", LF */
    char *end = buffer + sizeof buffer;
    char *p = end;
    *--p = '\n';
    switch (tag) {
    case 0: case 1: p = digits(p, buffer + 3, value, tag == 1); break;
    case 2: case 3: {
        const char *text = tag == 3 ? "()" : scalar ? "true" : "false";
        size_t size = tag == 3 ? 2 : scalar ? 4 : 5;
        p -= size;
        for (size_t i = 0; i < size; ++i) p[i] = text[i];
        break;
    }
    case 4: case 5:
        *--p = ')';
        p = digits(p, buffer + 6, lean_ctor_get(value, 1), tag == 5);
        *--p = ' ';
        *--p = ',';
        p = digits(p, buffer + 4, lean_ctor_get(value, 0), tag == 5);
        *--p = '(';
        break;
    default: _Exit(1);
    }
    if (label) {
        *--p = ' ';
        *--p = '=';
        *--p = ' ';
    }
    write_bytes(fd, p, (size_t)(end - p));
}
