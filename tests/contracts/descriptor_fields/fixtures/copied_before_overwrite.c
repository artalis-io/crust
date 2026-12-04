#include "holders.h"

/* A reference copied out of the member survives a later overwrite. */
int copied_before_overwrite(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = first;
    PoolAllocator *saved = h->alloc;
    h->alloc = second;
    pool_free(saved, h, sizeof(struct holder));
    return 4;
}
