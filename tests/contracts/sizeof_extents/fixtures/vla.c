#include "sx_alloc.h"

/* Refuse: a variable-length array type has no constant size. */
extern int count;

int vla(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, sizeof(int[count]));
    if (!p)
        return 1;
    sx_free(allocator, p, 16);
    return 0;
}
