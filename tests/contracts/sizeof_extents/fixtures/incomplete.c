#include "sx_alloc.h"

/* Refuse: the size of an incomplete type is not established. */
struct opaque;

int incomplete(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, sizeof(struct opaque));
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(struct opaque));
    return 0;
}
