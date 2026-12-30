/* The small subset of the checked stream ABI exercised directly by C probes. */
#include <lean/lean.h>
typedef lean_object *Value;
void vastitas_io_start_v1(void);
void vastitas_io_begin_v1(void);
void vastitas_io_literal_v1(const char *, uint64_t);
Value vastitas_io_end_v1(void);
Value vastitas_io_flush_v1(void);
Value vastitas_io_show_v1(Value, Value, uint32_t);
Value vastitas_io_peek_v1(Value);
Value vastitas_io_read_v1(uint32_t);
Value vastitas_io_read_vec_v1(uint32_t, Value);
Value vastitas_io_token_v1(uint32_t, Value);
Value vastitas_io_at_v1(Value, Value);
Value vastitas_io_length_v1(Value);
uint32_t vastitas_io_finish_v1(Value);
