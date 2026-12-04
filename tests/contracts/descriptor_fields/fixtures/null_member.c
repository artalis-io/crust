#include "holders.h"

int null_member(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = NULL;
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
