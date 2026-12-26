#include <stdarg.h>
#include <lean/lean.h>

/* Calls of indexed primitives (#1018). The semantics are the compiled Lean
   functions of VastitasKernel.PrimitiveRuntime. This adapter only passes their
   operands. As in exact.c, a call borrows its operands and returns an owned
   object. A Bool is a C uint32_t. */
extern lean_obj_res vastitas_primitive_operand_nat(lean_obj_arg);
extern lean_obj_res vastitas_primitive_operand_int(lean_obj_arg);
extern lean_obj_res vastitas_primitive_operand_push(lean_obj_arg, lean_obj_arg);
extern lean_obj_res vastitas_primitive_run(lean_obj_arg, lean_obj_arg);
extern uint32_t vastitas_primitive_result_bool(lean_obj_arg);
extern lean_obj_res vastitas_primitive_result_nat(lean_obj_arg);
extern lean_obj_res vastitas_primitive_result_pair(lean_obj_arg);
extern lean_obj_res vastitas_primitive_result_indexed(lean_obj_arg);

/* The tags of LLVM.ExactFlow.kindTag that an operand can have. */
enum { TAG_INT = 0, TAG_NAT = 1, TAG_INDEXED = 6 };

/* The compiler has evaluated every emitted call, so this is a broken module. */
static LEAN_NORETURN void stop(void) {
    lean_internal_panic("invalid call of an indexed primitive");
}

static lean_obj_res run(const char *call, uint32_t count, va_list operands) {
    lean_object *reversed = lean_box(0);
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t tag = va_arg(operands, uint32_t);
        lean_object *value = va_arg(operands, lean_object *);
        lean_inc(value);
        if (tag == TAG_INT) value = vastitas_primitive_operand_int(value);
        else if (tag == TAG_NAT) value = vastitas_primitive_operand_nat(value);
        else if (tag != TAG_INDEXED) stop();
        reversed = vastitas_primitive_operand_push(value, reversed);
    }
    return vastitas_primitive_run(lean_mk_string(call), reversed);
}

/* An owned value from an owned Option. */
static lean_obj_res some_value(lean_obj_arg option) {
    if (lean_is_scalar(option)) stop();
    lean_object *value = lean_ctor_get(option, 0);
    lean_inc(value);
    lean_dec(option);
    return value;
}

#define RUN(result, call, count)      \
    va_list operands;                 \
    va_start(operands, count);        \
    lean_object *result = run(call, count, operands); \
    va_end(operands)

uint32_t vastitas_primitive_bool_v1(const char *call, uint32_t count, ...) {
    RUN(result, call, count);
    uint32_t value = vastitas_primitive_result_bool(result);
    if (value > 1) stop();
    return value;
}

lean_obj_res vastitas_primitive_nat_v1(const char *call, uint32_t count, ...) {
    RUN(result, call, count);
    return some_value(vastitas_primitive_result_nat(result));
}

lean_obj_res vastitas_primitive_pair_v1(const char *call, uint32_t count, ...) {
    RUN(result, call, count);
    return some_value(vastitas_primitive_result_pair(result));
}

lean_obj_res vastitas_primitive_indexed_v1(const char *call, uint32_t count, ...) {
    RUN(result, call, count);
    return some_value(vastitas_primitive_result_indexed(result));
}

/* A program that calls primitives also initializes their Lean modules. */
extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_vastitas__kernel_VastitasKernel_PrimitiveRuntime(uint8_t builtin);
void vastitas_initialize_primitives_v1(void) {
    lean_initialize_runtime_module();
    lean_object *result = initialize_vastitas__kernel_VastitasKernel_PrimitiveRuntime(1);
    if (!lean_io_result_is_ok(result)) stop();
    lean_dec_ref(result);
    lean_io_mark_end_initialization();
}
