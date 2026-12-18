#include <lean/lean.h>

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
