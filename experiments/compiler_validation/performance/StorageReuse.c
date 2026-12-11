/* Plain-C equivalent of the reuse program of storage_reuse.py (#753).
 *
 * The same three malloc buffers, the same layouts and values. Each call copies
 * the source into the scratch and the scratch into the destination, one column
 * at a time, as an equivalent C program writes it. The compiler barrier after
 * each call keeps the compiler from merging or removing the copies of repeated
 * calls; it emits no instruction. The program checks the same cells as the
 * Vastitas program, frees every buffer and exits with status 0 on a match. */
#include "case.h"
#include <stdlib.h>
#include <string.h>

static void copy_columns(cell_t *target, unsigned long target_leading,
                         const cell_t *source, unsigned long source_leading) {
    for (unsigned long column = 0; column < CASE_COLUMNS; ++column)
        memcpy(target + column * target_leading, source + column * source_leading,
               CASE_ROWS * sizeof(cell_t));
}

int main(void) {
    cell_t *source = malloc(SOURCE_CAPACITY * sizeof(cell_t));
    cell_t *scratch = malloc(SCRATCH_CAPACITY * sizeof(cell_t));
    cell_t *destination = malloc(DESTINATION_CAPACITY * sizeof(cell_t));
    if (!source || !scratch || !destination) return 2;
    cell_t *input = source + SOURCE_OFFSET, *work = scratch + SCRATCH_OFFSET;
    cell_t *output = destination + DESTINATION_OFFSET;
    for (unsigned long column = 0; column < CASE_COLUMNS; ++column)
        for (unsigned long row = 0; row < CASE_ROWS; ++row) {
            input[row + column * SOURCE_LEADING] = fill_value;
            work[row + column * SCRATCH_LEADING] = sentinel;
        }
    for (unsigned i = 0; i < sizeof(patches) / sizeof(patches[0]); ++i)
        input[patches[i].row + patches[i].column * SOURCE_LEADING] = patches[i].value;
    for (unsigned call = 0; call < CASE_CALLS; ++call) {
        copy_columns(work, SCRATCH_LEADING, input, SOURCE_LEADING);
        copy_columns(output, DESTINATION_LEADING, work, SCRATCH_LEADING);
        __asm__ volatile("" : : "r"(output), "r"(work) : "memory");
    }
    int status = 0;
    for (unsigned i = 0; i < sizeof(checked) / sizeof(checked[0]); ++i)
        if (memcmp(&output[checked[i].row + checked[i].column * DESTINATION_LEADING], &checked[i].value,
                   sizeof(cell_t)))
            status = 1;
    free(destination);
    free(scratch);
    free(source);
    return status;
}
