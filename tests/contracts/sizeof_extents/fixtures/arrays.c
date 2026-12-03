#include "sx_alloc.h"

/* Accept: array types with constant extents, written directly and through a typedef. */
typedef unsigned char block[24];

int arrays(SxAllocator *allocator)
{
    int *row = sx_malloc(allocator, sizeof(int[5]));
    if (!row)
        return 1;
    unsigned char *bytes = sx_malloc(allocator, sizeof(block));
    if (!bytes) {
        sx_free(allocator, row, sizeof(int[5]));
        return 2;
    }
    sx_free(allocator, bytes, sizeof(block));
    sx_free(allocator, row, sizeof(int[5]));
    return 0;
}
