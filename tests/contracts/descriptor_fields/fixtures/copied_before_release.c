#include "holders.h"

/* A reference copied out of the member stays valid after the record is released. */
int copied_before_release(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    PoolAllocator *saved = h->alloc;
    char *b = pool_alloc(saved, 8);
    pool_free(pool, h, sizeof(struct holder));
    if (!b)
        return 0;
    pool_free(saved, b, 8);
    return 5;
}
