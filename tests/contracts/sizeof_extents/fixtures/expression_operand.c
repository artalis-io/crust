#include "sx_alloc.h"

/* Refuse: sizeof applied to an expression is outside this extension. */
int expression_operand(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, sizeof *allocator);
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(SxAllocator));
    return 0;
}
