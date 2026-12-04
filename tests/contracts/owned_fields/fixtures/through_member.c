#include "owners.h"

/* The child is acquired and released through the record's descriptor member,
   with an integer member beside it. */
int through_member(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = pool;
    h->size = 16;
    h->data = pool_alloc(h->alloc, 16);
    if (!h->data) {
        pool_free(h->alloc, h, sizeof(struct holder));
        return 0;
    }
    pool_free(h->alloc, h->data, 16);
    pool_free(pool, h, sizeof(struct holder));
    return 5;
}
