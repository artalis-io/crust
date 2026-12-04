#include "owners.h"

/* Extraction: the local takes ownership and the member becomes null. */
int extract(PoolAllocator *pool)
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
    pool_free(pool, h, sizeof(struct holder));
    pool_free(pool, taken, 16);
    return 4;
}
