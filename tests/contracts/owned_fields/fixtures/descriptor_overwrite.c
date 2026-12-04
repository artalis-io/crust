#include "owners.h"

int descriptor_overwrite(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = first;
    h->data = pool_alloc(h->alloc, 16);
    if (!h->data) {
        pool_free(first, h, sizeof(struct holder));
        return 0;
    }
    h->alloc = second;
    pool_free(h->alloc, h->data, 16);
    pool_free(first, h, sizeof(struct holder));
    return 1;
}
