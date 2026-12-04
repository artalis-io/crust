#include "holders.h"

int after_destruction(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    pool_free(pool, h, sizeof(struct holder));
    char *b = pool_alloc(h->alloc, 8);
    if (!b)
        return 0;
    pool_free(pool, b, 8);
    return 1;
}
