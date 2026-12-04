#include "owners.h"

int wrong_instance(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(first, 16);
    if (!h->data) {
        pool_free(first, h, sizeof(struct holder));
        return 0;
    }
    pool_free(second, h->data, 16);
    pool_free(first, h, sizeof(struct holder));
    return 1;
}
