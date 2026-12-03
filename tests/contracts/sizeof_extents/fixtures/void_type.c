#include "sx_alloc.h"

/* Refuse: sizeof(void) is a GNU extension (1), not an object type. */
int void_type(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, sizeof(void));
    if (!p)
        return 1;
    sx_free(allocator, p, 1);
    return 0;
}
