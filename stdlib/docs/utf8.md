# `std::utf8`

The [source module](../src/utf8/mod.vast) uses exact integers. The
[encoding model](../proofs/UTF8.lean) defines a well-formed byte
sequence as the encoding of a list of Unicode scalar values.

| Name | Kind | Contract |
| --- | --- | --- |
| `is_scalar` | function | Accept integers from 0 through 0x10FFFF except the surrogate range 0xD800 through 0xDFFF. |
| `encoded_width` | function | Return the number of UTF-8 bytes in one scalar, or zero for an invalid scalar. |

The checker supplies `from_bytes(bytes)` for a borrowed `&[U8]`. It returns
`Result<String, UTF8Error>`. The error's `offset` is the byte index of
the first invalid sequence. A `String` stores valid UTF-8. Use
`as_bytes()` to borrow its bytes or `as_bytes().to_vec()` to own a copy.
Use `byte_len()` for the number of bytes,
`scalar_len()` for the number of scalar values and `is_boundary(i)` to
test whether `i` falls at a scalar boundary, including the end.
