#include "owners.h"

int extracted_leak(PoolAllocator *pool)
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
    if (!taken)
        return 3;
    return 1;
}
