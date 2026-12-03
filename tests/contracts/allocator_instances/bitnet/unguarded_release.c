#include "bn_alloc.h"

/* Reject: bn_free forwards NULL to the free hook; the failed acquisition is released. */
int unguarded_release(BnAllocator *alloc)
{
    void *buf = bn_malloc(alloc, 16);
    bn_free(alloc, buf, 16);
    return 0;
}
