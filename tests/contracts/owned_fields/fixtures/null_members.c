#include "owners.h"

/* Null initialization manufactures no ownership: the null member tests false,
   and an acquisition may then fill it. */
int null_members(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = NULL;
    if (h->data) {
        pool_free(pool, h, sizeof(struct holder));
        return 9;
    }
    h->data = pool_alloc(pool, 16);
    if (h->data)
        pool_free(pool, h->data, 16);
    pool_free(pool, h, sizeof(struct holder));
    return 6;
}
