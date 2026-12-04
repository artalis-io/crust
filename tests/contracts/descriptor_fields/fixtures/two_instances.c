#include "holders.h"

/* The record comes from one instance; its member designates the other. */
int two_instances(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = second;
    char *b = pool_alloc(h->alloc, 8);
    if (!b) {
        pool_free(first, h, sizeof(struct holder));
        return 0;
    }
    pool_free(second, b, 8);
    pool_free(first, h, sizeof(struct holder));
    return 3;
}
