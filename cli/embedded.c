// The files that `cli/Embedded.lean` reads. Lake writes them next to this unit
// before it compiles the module, and the assembler copies their bytes.
#include <lean/lean.h>
#include <string.h>

#ifdef __APPLE__
#define SECTION ".section __TEXT,__const"
#define SYMBOL(name) "_" #name
#else
#define SECTION ".section .rodata"
#define SYMBOL(name) #name
#endif

#define EMBED(name, file) \
    __asm__(SECTION "\n.globl " SYMBOL(name##_start) "\n" SYMBOL(name##_start) ":\n.incbin \"" file "\"\n" \
            ".globl " SYMBOL(name##_end) "\n" SYMBOL(name##_end) ":\n.byte 0\n.text\n"); \
    extern const uint8_t name##_start[], name##_end[]; \
    lean_obj_res name(void) { \
        size_t size = (size_t)(name##_end - name##_start); \
        lean_object *bytes = lean_alloc_sarray(1, size, size); \
        memcpy(lean_sarray_cptr(bytes), name##_start, size); \
        return bytes; \
    }

EMBED(vastitas_embedded_identity, "identity.json")
EMBED(vastitas_embedded_storage, "libvastitas_llvm_storage.a")
EMBED(vastitas_embedded_primitive, "libvastitas_llvm_primitive.a")
