#include "owners.h"

int after_child_release(PoolAllocator *pool)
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
    if (h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 2;
    }
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
