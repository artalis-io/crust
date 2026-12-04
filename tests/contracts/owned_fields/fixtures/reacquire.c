#include "owners.h"

/* A reacquired record starts with no children and acquires its own. */
int reacquire(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(pool, 16);
    if (h->data)
        pool_free(pool, h->data, 16);
    pool_free(pool, h, sizeof(struct holder));
    h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(pool, 8);
    if (!h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 0;
    }
    pool_free(pool, h->data, 8);
    pool_free(pool, h, sizeof(struct holder));
    return 7;
}
