#include "owners.h"

int outstanding_child(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(pool, 16);
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
