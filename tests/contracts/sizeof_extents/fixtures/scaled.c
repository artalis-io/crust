#include "sx_alloc.h"

/* Refuse: arithmetic on sizeof is not a single type extent. */
int scaled(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, 2 * sizeof(long));
    if (!p)
        return 1;
    sx_free(allocator, p, 16);
    return 0;
}
