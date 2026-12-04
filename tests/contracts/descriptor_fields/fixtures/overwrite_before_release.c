#include "holders.h"

/* The member is overwritten with another instance before the record's release. */
int overwrite_before_release(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = first;
    h->alloc = second;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 1;
}
