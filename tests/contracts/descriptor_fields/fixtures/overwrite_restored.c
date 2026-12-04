#include "holders.h"

/* Overwritten, then restored before use. */
int overwrite_restored(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = second;
    h->alloc = first;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 6;
}
