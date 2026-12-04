#include "owners.h"

int stale_reacquire(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(pool, 16);
    if (!h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 0;
    }
    pool_free(pool, h->data, 16);
    h->data = NULL;
    pool_free(pool, h, sizeof(struct holder));
    h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    if (h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 2;
    }
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
