#include "holders.h"

/* The record is released through the allocator stored in its own member. */
int store_release(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    h->value = 1;
    int v = h->value;
    pool_free(h->alloc, h, sizeof(struct holder));
    return v;
}
