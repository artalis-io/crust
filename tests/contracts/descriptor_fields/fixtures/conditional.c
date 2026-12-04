#include "holders.h"

/* The member is stored only when a second acquisition succeeds. */
int conditional(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    char *t = pool_alloc(pool, 8);
    if (t) {
        h->alloc = pool;
        pool_free(pool, t, 8);
    }
    pool_free(h->alloc, h, sizeof(struct holder));
    return 1;
}
