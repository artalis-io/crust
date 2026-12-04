#include "holders.h"

/* The member of the first lifetime is not inherited by the second. */
int stale_reacquire(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    pool_free(h->alloc, h, sizeof(struct holder));
    h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 1;
}
