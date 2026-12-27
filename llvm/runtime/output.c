#include <lean/lean.h>
#include "streams.h"

/* Indexed stream methods stop on a failed explicit write. Normal return
   passes the computed status through the same host barrier as StdIO. */
uint32_t vastitas_output_finish_v1(uint32_t status) {
    return finish_output(status);
}

static LEAN_NORETURN void stop(void) {
    (void)drain();
    _Exit(1);
}

static void write_output(const char *bytes, size_t length) {
    if (buffer_output(bytes, length) || (terminal && drain())) _Exit(1);
}

/* An upper bound on the characters of the integer, its sign included. A
   number below 2^(k+1) has at most k/3 + 1 decimal digits. */
static size_t width(b_lean_obj_arg value, bool natural) {
    if (lean_is_scalar(value)) return 21;
    if (natural) lean_inc(value);
    lean_object *n = natural ? value : lean_nat_abs(value);
    lean_object *log = lean_nat_log2(n);
    if (!lean_is_scalar(log)) _Exit(1);
    size_t digits = lean_unbox(log) / 3 + 2;
    lean_dec(n);
    return digits;
}

/* Borrow the integer, consuming only the working magnitude. A loop can compute
   a number of any size, so the caller reserves `width` characters. Build
   backward in groups of nine digits. The common scalar path needs neither a
   heap buffer nor a big-integer conversion. */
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
    if (terminal < 0) start_output();
    if (label) {
        before_stderr();
        if (write_bytes(2, label, length)) _Exit(1);
    }
    size_t needed = 8; /* pair punctuation, " = ", LF */
    if (tag <= 1) needed += width(value, tag == 1);
    if (tag == 4 || tag == 5)
        needed += width(lean_ctor_get(value, 0), tag == 5) + width(lean_ctor_get(value, 1), tag == 5);
    char small[2 * (1234 + 1) + 8];
    char *buffer = needed <= sizeof small ? small : malloc(needed);
    if (!buffer) stop();
    char *end = buffer + (buffer == small ? sizeof small : needed);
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
    if (label) {
        if (write_bytes(2, p, (size_t)(end - p))) _Exit(1);
    }
    else write_output(p, (size_t)(end - p));
    if (buffer != small) free(buffer);
}
