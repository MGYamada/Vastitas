/* Hosted StdIO ABI, LP64.  A call borrows its arguments and returns one
   owned Lean object unless stated otherwise.  Constructors own their fields.
   The checked entry is single-threaded and runs exactly once.  The input
   buffer and ordering barrier belong to that host, never to a computation. */
#include <lean/lean.h>

#include "streams.h"

extern ptrdiff_t read(int, void *, size_t);

typedef lean_object *Value;
typedef Value (*Step)(Value);
extern uint32_t vastitas_exit_status_v1(Value);
enum { UNEXPECTED_EOF, INVALID_UTF8, INVALID_INTEGER, OUT_OF_RANGE, READ_FAULT, WRITE_FAULT };
enum { INTEGER, NATURAL, BOOLEAN, UNIT, TEXT, INT_PAIR, NAT_PAIR, REAL32, REAL64 };

static Value keep(Value value) {
    lean_inc(value);
    return value;
}

/* Internal constructor consumes its payload. */
static Value box(unsigned tag, Value payload) {
    Value result = lean_alloc_ctor(tag, 1, 0);
    lean_ctor_set(result, 0, payload);
    return result;
}
static Value ok(Value payload) { return box(0, payload); }
static Value error(Value detail) { return box(1, detail); }
static Value fault(unsigned tag, unsigned code) { return error(box(tag, lean_unsigned_to_nat(code))); }

Value vastitas_io_box_v1(uint32_t tag, Value value) { return box(tag, keep(value)); }
Value vastitas_io_get_v1(Value value) { return keep(lean_ctor_get(value, 0)); }
/* Scalar cells are private to their declaring frame. Both operands
   are borrowed, including when the new value is already in the cell. */
Value vastitas_io_set_v1(Value cell, Value value) {
    Value old = lean_ctor_get(cell, 0);
    lean_ctor_set(cell, 0, keep(value));
    lean_dec(old);
    return lean_box(0);
}
Value vastitas_io_f32_v1(uint32_t bits) { return lean_box_uint32(bits); }
Value vastitas_io_f64_v1(uint64_t bits) { return lean_box_uint64(bits); }
uint32_t vastitas_io_bits32_v1(Value value) { return lean_unbox_uint32(value); }
uint64_t vastitas_io_bits64_v1(Value value) { return lean_unbox_uint64(value); }
/* An owned complex scalar stores two raw fields without object references.
   A projection reads just the requested field from the borrowed scalar. */
Value vastitas_io_z32_v1(uint32_t re, uint32_t im) {
    Value z = lean_alloc_ctor(0, 0, 8);
    lean_ctor_set_uint32(z, 0, re);
    lean_ctor_set_uint32(z, 4, im);
    return z;
}
Value vastitas_io_z64_v1(uint64_t re, uint64_t im) {
    Value z = lean_alloc_ctor(0, 0, 16);
    lean_ctor_set_uint64(z, 0, re);
    lean_ctor_set_uint64(z, 8, im);
    return z;
}
uint32_t vastitas_io_part32_v1(Value z, uint32_t im) {
    return lean_ctor_get_uint32(z, im ? 4 : 0);
}
uint64_t vastitas_io_part64_v1(Value z, uint32_t im) {
    return lean_ctor_get_uint64(z, im ? 8 : 0);
}

/* The scrutinee owns this reference until the selected arm returns. */
Value vastitas_io_peek_v1(Value value) { return lean_ctor_get(value, 0); }
Value vastitas_io_not_v1(Value value) { return lean_box(!lean_unbox(value)); }
Value vastitas_io_equal_bool_v1(Value a, Value b) { return lean_box(a == b); }
/* I64 uses a contiguous array of 8-byte signed words. Int uses an
   object array so arbitrary magnitudes remain representable. Scalar
   arrays are disjoint from strings and are never passed to from_bytes. */
static Value i64_vector(size_t capacity) {
    return lean_alloc_sarray(sizeof(int64_t), 0, capacity);
}

static void put_i64(Value vector, size_t i, int64_t n) {
    __builtin_memcpy(lean_sarray_cptr(vector) + sizeof(n) * i, &n, sizeof(n));
}

Value vastitas_io_vector_v1(uint32_t bounded, uint32_t capacity) {
    return bounded ? i64_vector(capacity) : lean_alloc_array(0, capacity);
}

/* The checked literal builder emits exactly capacity pushes, consuming
   each builder. Only the object representation retains its elements. */
Value vastitas_io_push_v1(Value builder, Value item) {
    if (!lean_is_sarray(builder)) return lean_array_push(builder, keep(item));
    size_t i = lean_sarray_size(builder);
    if (i >= lean_sarray_capacity(builder)) _Exit(1);
    put_i64(builder, i, (int64_t)lean_int64_of_int(item));
    lean_sarray_set_size(builder, i + 1);
    return builder;
}
uint32_t vastitas_io_tag_v1(Value value) { return lean_obj_tag(value); }
Value vastitas_io_scalar_v1(uint32_t value) { return lean_box(value); }
Value vastitas_io_text_v1(const char *text, uint64_t length, uint64_t scalars) {
    return lean_mk_string_unchecked(text, length, scalars);
}
/* Views retain one original string and a byte interval, never another
   view. Only validated scalar boundaries reach the constructor. */
typedef struct { Value owner; size_t start, size; } Text;

static Text window(Value text) {
    if (lean_is_string(text)) return (Text){text, 0, lean_string_size(text) - 1};
    return (Text){lean_ctor_get(text, 0), lean_ctor_get_usize(text, 1), lean_ctor_get_usize(text, 2)};
}

static const char *data(Text view) {
    return lean_string_cstr(view.owner) + view.start;
}

Value vastitas_io_equal_v1(Value a, Value b) {
    Text x = window(a), y = window(b);
    return lean_box(x.size == y.size && !__builtin_memcmp(data(x), data(y), x.size));
}

/* A step is a direct compiled function, closed over a single owned value.
   The pure step has no function.  The compiler generates the bind wrappers:
   they run their operand and pass its entire value (including Err) onward. */
Value vastitas_io_make_v1(Step step, Value value) {
    _Static_assert(sizeof(Step) == sizeof(size_t), "LP64 function pointer required");
    Value result = lean_alloc_ctor(0, 1, sizeof(size_t));
    lean_ctor_set(result, 0, keep(value));
    lean_ctor_set_usize(result, 1, (size_t)step);
    return result;
}
Value vastitas_io_run_v1(Value action) {
    Step step = (Step)lean_ctor_get_usize(action, 1);
    Value arg = lean_ctor_get(action, 0);
    return step ? step(arg) : keep(arg);
}

static unsigned char input[65536];
static size_t cursor, available, position;
static int ended, read_error, skipping;
static Value token;

/* Fill a window of at most four bytes across any number of short reads.
   A failed read remains distinguishable from a clean end of file. */
static int look(size_t needed) {
    while (available - cursor < needed) {
        if (ended || read_error) return 0;
        available -= cursor;
        if (available) __builtin_memmove(input, input + cursor, available);
        cursor = 0;
        ptrdiff_t count = read(0, input + available, sizeof input - available);
        if (count > 0) available += (size_t)count;
        else if (!count) ended = 1;
        else if (OS_ERROR != INTERRUPTED) read_error = OS_ERROR;
    }
    return 1;
}

static int white(unsigned c) {
    return (9 <= c && c <= 13) || c == 32 || c == 0x85 || c == 0xa0 || c == 0x1680 ||
        (0x2000 <= c && c <= 0x200a) || c == 0x2028 || c == 0x2029 ||
        c == 0x202f || c == 0x205f || c == 0x3000;
}

/* Table 3-7.  At a bad continuation, consume just the first byte.  A
   continuation may itself begin the separator that ends the bad token. */
static unsigned scalar_width(unsigned lead) {
    if (lead < 0x80) return 1;
    if (lead < 0xc2 || lead > 0xf4) return 0;
    return lead < 0xe0 ? 2 : lead < 0xf0 ? 3 : 4;
}

static int continuation(unsigned lead, unsigned i, unsigned b) {
    if (b < 0x80 || b > 0xbf) return 0;
    if (i != 1) return 1;
    if (lead == 0xe0) return b >= 0xa0;
    if (lead == 0xed) return b <= 0x9f;
    if (lead == 0xf0) return b >= 0x90;
    if (lead == 0xf4) return b <= 0x8f;
    return 1;
}

static unsigned scalar(unsigned *code) {
    unsigned lead = input[cursor];
    unsigned n = scalar_width(lead);
    if (n <= 1) { *code = lead; return n; }
    unsigned c = lead & (0x7fu >> n);
    for (unsigned i = 1; i < n; ++i) {
        if (!look(i + 1)) return 0;
        unsigned b = input[cursor + i];
        if (!continuation(lead, i, b)) return 0;
        c = (c << 6) | (b & 0x3f);
    }
    *code = c;
    return n;
}

/* Reserve space for a validated token, reusing the host allocation after
   the last loan.  The exclusive check also covers retained native aliases. */
static void reserve(size_t length, size_t extra) {
    if (length > SIZE_MAX - extra - sizeof(lean_string_object) - 1) _Exit(1);
    size_t needed = length + extra + 1;
    size_t capacity = token ? lean_string_capacity(token) : 0;
    if (needed <= capacity && lean_is_exclusive(token)) return;
    size_t next = 64;
    while (next < needed && next <= SIZE_MAX / 2) next *= 2;
    Value result = lean_alloc_string(1, next < needed ? needed : next, 0);
    if (length) __builtin_memcpy(lean_to_string(result)->m_data, lean_string_cstr(token), length);
    if (token) lean_dec(token);
    token = result;
}

/* No Result allocation on the success path of a bulk read.  The only
   published strings have a complete sequence of validated scalar values. */
static Value next_token(int *found) {
    size_t length = 0, chars = 0;
    *found = 0;
    while (look(1)) {
        unsigned code;
        unsigned n = scalar(&code);
        if (read_error) break;
        if (!n) {
            ++cursor;
            size_t bad = position++;
            if (!skipping) {
                skipping = 1;
                return error(box(INVALID_UTF8, lean_usize_to_nat(bad)));
            }
            continue;
        }
        const unsigned char *bytes = input + cursor;
        cursor += n;
        position += n;
        if (white(code)) {
            skipping = 0;
            if (length) break;
        } else if (!skipping) {
            reserve(length, n);
            __builtin_memcpy(lean_to_string(token)->m_data + length, bytes, n);
            length += n;
            ++chars;
        }
    }
    if (read_error) return fault(READ_FAULT, (unsigned)read_error);
    if (length) {
        lean_string_object *s = lean_to_string(token);
        s->m_data[length] = 0;
        s->m_size = length + 1;
        s->m_length = chars;
        *found = 1;
    }
    return NULL;
}

/* Only after successful validation do we commit the new string to dst.
   dst is the compiler's mutable cell.  Other values may share its old
   string, so never mutate a nonexclusive string in place. */
Value vastitas_io_token_v1(uint32_t optional, Value dst) {
    int found;
    Value failure = next_token(&found);
    if (failure) return failure;
    if (!found) return optional ? ok(lean_box(0)) : error(lean_box(UNEXPECTED_EOF));
    Value value;
    if (dst) {
        size_t size = lean_string_size(token);
        Value old = lean_ctor_get(dst, 0);
        if (lean_is_exclusive(old) && lean_string_capacity(old) >= size) {
            __builtin_memcpy(lean_to_string(old)->m_data, lean_string_cstr(token), size);
            lean_to_string(old)->m_size = size;
            lean_to_string(old)->m_length = lean_string_len(token);
        } else {
            Value copy = lean_mk_string_unchecked(lean_string_cstr(token), size - 1, lean_string_len(token));
            lean_ctor_set(dst, 0, copy);
            lean_dec(old);
        }
        value = lean_box(0);
    } else value = keep(token);
    return ok(optional ? box(1, value) : value);
}

static int ascii_space(unsigned c) { return (9 <= c && c <= 13) || c == 32; }

/* Commit only a complete ASCII decimal followed by an ASCII separator.
   Every token through 18 digits fits in I64. No work window is consumed
   on a miss: the common Unicode scanner sees the original token, including
   an invalid suffix, an incomplete tail, or a separator split over reads. */
static int compact_decimal(int64_t *out) {
    if (skipping || read_error || (cursor == available && !look(1))) return 0;
    size_t i = cursor;
    while (i < available && ascii_space(input[i])) ++i;
    if (i == available) return 0;
    int negative = input[i] == '-';
    size_t start = i + (size_t)negative;
    uint64_t magnitude = 0;
    for (i = start; i < available; ++i) {
        unsigned d = (unsigned)input[i] - '0';
        if (d > 9) break;
        magnitude = magnitude * 10 + d;
    }
    if (i == start || i - start > 18 || i == available || !ascii_space(input[i])) return 0;
    position += i + 1 - cursor;
    cursor = i + 1;
    *out = negative ? -(int64_t)magnitude : (int64_t)magnitude;
    return 1;
}

/* A NULL big pointer requests bounded I64. On success write either the
   signed word or an owned arbitrary precision value. Validate all digits
   even after overflow. Strip leading zeroes before base detection. */
static Value decimal(int64_t *word, Value *big) {
    if (compact_decimal(word)) return NULL;
    int found;
    Value failure = next_token(&found);
    if (failure) return failure;
    if (!found) return error(lean_box(UNEXPECTED_EOF));
    const char *text = lean_string_cstr(token);
    size_t size = lean_string_size(token) - 1;
    int negative = text[0] == '-';
    size_t start = (size_t)negative;
    if (start == size) return error(lean_box(INVALID_INTEGER));
    uint64_t magnitude = 0, limit = (uint64_t)INT64_MAX + (unsigned)negative;
    int overflow = 0;
    for (size_t i = start; i < size; ++i) {
        unsigned digit = (unsigned)(text[i] - '0');
        if (digit > 9) return error(lean_box(INVALID_INTEGER));
        if (magnitude > (limit - digit) / 10) overflow = 1;
        else magnitude = magnitude * 10 + digit;
    }
    if (overflow) {
        if (!big) return error(lean_box(OUT_OF_RANGE));
        while (text[start] == '0') ++start;
        Value n = lean_cstr_to_int(text + start);
        *big = negative ? lean_int_neg(n) : n;
        if (negative) lean_dec(n);
    } else if (magnitude > (uint64_t)INT64_MAX) *word = INT64_MIN;
    else *word = negative ? -(int64_t)magnitude : (int64_t)magnitude;
    return NULL;
}

Value vastitas_io_read_v1(uint32_t bounded) {
    int64_t word;
    Value big = NULL;
    Value failure = decimal(&word, bounded ? NULL : &big);
    return failure ? failure : ok(big ? big : lean_int64_to_int(word));
}

/* Unlike a scalar Int, a scalar Nat may occupy all 63 payload bits. */
static int count_of(Value n, size_t *result) {
    if (lean_is_scalar(n)) {
        int64_t i = lean_scalar_to_int64(n);
        if (i < 0) return 0;
        *result = (size_t)i;
    } else {
        if (lean_int_lt(n, lean_box(0))) return 0;
        Value natural = lean_nat_abs(n);
        int fits = lean_is_scalar(natural);
        if (fits) *result = lean_unbox(natural);
        lean_dec(natural);
        if (!fits) return 0;
    }
    return *result <= (SIZE_MAX - sizeof(lean_array_object)) / sizeof(Value);
}

Value vastitas_io_read_vec_v1(uint32_t bounded, Value count) {
    size_t n;
    if (!count_of(count, &n)) return error(lean_box(OUT_OF_RANGE));
    /* Do not commit memory for an untrusted length before any input arrives. */
    size_t capacity = n < 4096 ? n : 4096;
    if (bounded) {
        Value vector = i64_vector(capacity);
        for (size_t i = 0; i < n; ++i) {
            int64_t word;
            Value failure = decimal(&word, NULL);
            if (failure) { lean_dec(vector); return failure; }
            if (i == capacity) {
                /* count_of bounds n by SIZE_MAX / 8 on the LP64 host. */
                capacity = 4 * i < n ? 4 * i : n;
                Value grown = i64_vector(capacity);
                __builtin_memcpy(lean_sarray_cptr(grown), lean_sarray_cptr(vector), i * sizeof(word));
                lean_dec(vector);
                vector = grown;
            }
            put_i64(vector, i, word);
        }
        lean_sarray_set_size(vector, n);
        return ok(vector);
    }
    Value vector = lean_alloc_array(0, capacity);
    for (size_t i = 0; i < n; ++i) {
        int64_t word;
        Value big = NULL;
        Value failure = decimal(&word, &big);
        if (failure) { lean_dec(vector); return failure; }
        vector = lean_array_push(vector, big ? big : lean_int64_to_int(word));
    }
    return ok(vector);
}

static size_t vector_length(Value v) {
    return lean_is_sarray(v) ? lean_sarray_size(v) : lean_array_size(v);
}

Value vastitas_io_length_v1(Value vector) { return lean_usize_to_nat(vector_length(vector)); }

Value vastitas_io_at_v1(Value vector, Value index) {
    size_t i;
    if (!count_of(index, &i) || i >= vector_length(vector)) return lean_box(0);
    if (!lean_is_sarray(vector)) return box(1, lean_array_uget(vector, i));
    int64_t word;
    __builtin_memcpy(&word, lean_sarray_cptr(vector) + i * sizeof(word), sizeof(word));
    return box(1, lean_int64_to_int(word));
}

/* An output operation starts after evaluation of every argument.  There
   are no user callbacks between begin and end.  Report at most the first
   error of the operation and never retry a delivered prefix. */
static int output_error, channel;

Value vastitas_io_flush_v1(void) {
    int code = drain();
    return code ? fault(WRITE_FAULT, (unsigned)code) : ok(lean_box(0));
}

void vastitas_io_begin_v1(void) {
    channel = 1;
    output_error = deferred;
    deferred = 0;
}

static void emit(const char *p, size_t n) {
    if (output_error || !n) return;
    if (channel == 2) {
        output_error = write_bytes(2, p, n);
        return;
    }
    output_error = buffer_output(p, n);
}

void vastitas_io_literal_v1(const char *p, uint64_t length) { emit(p, length); }

/* Print magnitude in base 10^9 or 2^30 groups.  Reserve digits for the
   actual value only.  Even very wide constant padding uses a fixed buffer. */
static void number(Value value, int natural, int binary, size_t width) {
    int negative = !natural && lean_int_lt(value, lean_box(0));
    Value n = natural ? keep(value) : lean_nat_abs(value);
    size_t bits = 64;
    if (!lean_is_scalar(n)) {
        Value log = lean_nat_log2(n);
        if (!lean_is_scalar(log)) _Exit(1);
        bits = lean_unbox(log) + 1;
    }
    char small[512];
    size_t size = binary ? bits : bits / 3 + 1;
    char *buffer = size <= sizeof small ? small : malloc(size);
    if (!buffer) _Exit(1);
    char *end = buffer + size, *p = end;
    unsigned base = binary ? 2 : 10, group = binary ? 30 : 9;
    Value radix = lean_box(binary ? 1073741824u : 1000000000u);
    while (!lean_is_scalar(n)) {
        Value rem = lean_nat_mod(n, radix);
        Value next = lean_nat_div(n, radix);
        lean_dec(n);
        n = next;
        size_t part = lean_unbox(rem);
        lean_dec(rem);
        for (unsigned i = 0; i < group; ++i) {
            if (p == buffer) _Exit(1);
            *--p = (char)('0' + part % base);
            part /= base;
        }
    }
    size_t top = lean_unbox(n);
    do {
        if (p == buffer) _Exit(1);
        *--p = (char)('0' + top % base);
        top /= base;
    } while (top);
    size_t digits = (size_t)(end - p);
    if (negative) emit("-", 1);
    if (width > digits + (size_t)negative) {
        size_t padding = width - digits - (size_t)negative;
        char zeros[1024];
        __builtin_memset(zeros, '0', sizeof zeros);
        while (padding && !output_error) {
            size_t chunk = padding < sizeof zeros ? padding : sizeof zeros;
            emit(zeros, chunk);
            padding -= chunk;
        }
    }
    emit(p, digits);
    if (buffer != small) free(buffer);
}

void vastitas_io_field_v1(Value value, uint32_t tag, uint32_t binary, uint32_t width) {
    if (output_error) return;
    switch (tag) {
    case INTEGER: case NATURAL:
        number(value, tag == NATURAL, binary, width);
        break;
    case BOOLEAN:
        if (lean_unbox(value)) emit("true", 4); else emit("false", 5);
        break;
    case UNIT: emit("()", 2); break;
    case TEXT: {
        Text view = window(value);
        emit(data(view), view.size);
        break;
    }
    case REAL32: case REAL64: {
        char text[18] = {'0', 'x'};
        unsigned n = tag == REAL32 ? 8 : 16;
        uint64_t bits = tag == REAL32 ? lean_unbox_uint32(value) : lean_unbox_uint64(value);
        for (unsigned i = n; i; --i, bits >>= 4)
            text[i + 1] = "0123456789abcdef"[bits & 15];
        emit(text, 2 + n);
        break;
    }
    case INT_PAIR: case NAT_PAIR:
        emit("(", 1);
        number(lean_ctor_get(value, 0), tag == NAT_PAIR, 0, 0);
        emit(", ", 2);
        number(lean_ctor_get(value, 1), tag == NAT_PAIR, 0, 0);
        emit(")", 1);
        break;
    default: _Exit(1);
    }
}

Value vastitas_io_end_v1(void) {
    emit("\n", 1);
    if (!output_error && terminal) output_error = drain();
    return output_error ? fault(WRITE_FAULT, (unsigned)output_error) : ok(lean_box(0));
}

Value vastitas_io_show_v1(Value value, Value label, uint32_t tag) {
    before_stderr();
    channel = 2;
    output_error = 0;
    Text view = window(label);
    emit(data(view), view.size);
    emit(" = ", 3);
    vastitas_io_field_v1(value, tag, 0, 0);
    emit("\n", 1);
    return output_error ? fault(WRITE_FAULT, (unsigned)output_error) : ok(keep(value));
}

void vastitas_io_start_v1(void) {
    start_output();
}

/* Consume the entry's Int.  Preserve the status after reduction modulo 256. */
uint32_t vastitas_io_finish_v1(Value result) {
    uint32_t status = vastitas_exit_status_v1(result);
    if (token) { lean_dec(token); token = NULL; }
    return finish_output(status);
}

/* Pure UTF-8 operations.  Numeric offsets are byte offsets.  The text
   operand has already passed the scalar check. */
Value vastitas_io_bytes_v1(Value text) { return lean_usize_to_nat(window(text).size); }

Value vastitas_io_scalars_v1(Value text) {
    if (lean_is_string(text)) return lean_usize_to_nat(lean_string_len(text));
    Text view = window(text);
    const char *p = data(view);
    size_t chars = 0;
    for (size_t i = 0; i < view.size; ++i)
        chars += ((unsigned char)p[i] & 0xc0) != 0x80;
    return lean_usize_to_nat(chars);
}

static int boundary(Text view, size_t i) {
    return i == view.size || (i < view.size && ((unsigned char)data(view)[i] & 0xc0) != 0x80);
}

Value vastitas_io_boundary_v1(Value text, Value offset) {
    size_t i;
    return lean_box(count_of(offset, &i) && boundary(window(text), i));
}

Value vastitas_io_slice_v1(Value text, Value start, Value end) {
    Text view = window(text);
    size_t i, j;
    if (!count_of(start, &i) || !count_of(end, &j) || i > j ||
        !boundary(view, i) || !boundary(view, j)) return lean_box(0);
    if (i == 0 && j == view.size) return box(1, keep(text));
    Value result = lean_alloc_ctor(0, 1, 2 * sizeof(size_t));
    lean_ctor_set(result, 0, keep(view.owner));
    lean_ctor_set_usize(result, 1, view.start + i);
    lean_ctor_set_usize(result, 2, j - i);
    return box(1, result);
}

Value vastitas_io_bytes_of_v1(Value text) {
    Text view = window(text);
    const char *p = data(view);
    Value v = lean_alloc_array(view.size, view.size);
    for (size_t i = 0; i < view.size; ++i)
        lean_array_set_core(v, i, lean_box((unsigned char)p[i]));
    return v;
}

Value vastitas_io_from_bytes_v1(Value vector) {
    size_t n = lean_array_size(vector), i = 0, scalars = 0;
    while (i < n) {
        size_t lead;
        if (!count_of(lean_array_get_core(vector, i), &lead) || lead > 255) break;
        unsigned width = scalar_width((unsigned)lead);
        if (!width || width > n - i) break;
        for (unsigned j = 1; j < width; ++j) {
            size_t b;
            if (!count_of(lean_array_get_core(vector, i + j), &b) || b > 255 ||
                !continuation((unsigned)lead, j, (unsigned)b))
                return error(lean_usize_to_nat(i));
        }
        i += width;
        ++scalars;
    }
    if (i < n) return error(lean_usize_to_nat(i));
    Value text = lean_alloc_string(n + 1, n + 1, scalars);
    for (i = 0; i < n; ++i)
        lean_to_string(text)->m_data[i] = (char)lean_unbox(lean_array_get_core(vector, i));
    lean_to_string(text)->m_data[n] = 0;
    return ok(text);
}
