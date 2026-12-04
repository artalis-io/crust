#include "holders.h"

/* A second allocation is acquired and released through the stored member. */
int field_allocates(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    char *b = pool_alloc(h->alloc, 16);
    if (!b) {
        pool_free(pool, h, sizeof(struct holder));
        return 0;
    }
    pool_free(h->alloc, b, 16);
    pool_free(h->alloc, h, sizeof(struct holder));
    return 2;
}
