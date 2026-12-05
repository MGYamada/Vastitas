#include <lean/lean.h>

extern lean_obj_res vastitas_nat_decimal_v1(const char *);
extern lean_obj_res vastitas_nat_sub_v1(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res vastitas_nat_int_div_v1(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res vastitas_int_add_v1(b_lean_obj_arg, b_lean_obj_arg);
extern void vastitas_release_v1(lean_obj_arg);

lean_obj_res vq_exact(b_lean_obj_arg natural, b_lean_obj_arg divisor) {
    lean_obj_res five = vastitas_nat_decimal_v1("5");
    lean_obj_res remainder = vastitas_nat_sub_v1(natural, five);
    lean_obj_res quotient = vastitas_nat_int_div_v1(remainder, divisor);
    lean_obj_res result = vastitas_int_add_v1(quotient, quotient);
    vastitas_release_v1(quotient);
    vastitas_release_v1(remainder);
    vastitas_release_v1(five);
    return result;
}
