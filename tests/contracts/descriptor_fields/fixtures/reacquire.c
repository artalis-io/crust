#include "holders.h"

int reacquire(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    pool_free(h->alloc, h, sizeof(struct holder));
    h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 8;
}
