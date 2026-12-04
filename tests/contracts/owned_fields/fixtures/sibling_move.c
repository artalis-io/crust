#include "owners.h"

int sibling_move(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(pool, 16);
    if (!h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 0;
    }
    char *taken = h->data;
    h->data = NULL;
    h->spare = taken;
    h->data = h->spare;
    pool_free(pool, h->data, 16);
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
