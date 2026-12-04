#include "holders.h"

/* Two same-typed descriptor members referencing the same storage. */
int siblings(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->backup = pool;
    h->alloc = pool;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 7;
}
