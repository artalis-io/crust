#include "owners.h"

/* Two independently owned children from two instances; partial construction
   is cleaned up when the second acquisition fails. */
int two_children(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->data = pool_alloc(first, 16);
    if (!h->data) {
        pool_free(first, h, sizeof(struct holder));
        return 0;
    }
    h->spare = pool_alloc(second, 8);
    if (!h->spare) {
        pool_free(first, h->data, 16);
        pool_free(first, h, sizeof(struct holder));
        return 0;
    }
    pool_free(second, h->spare, 8);
    pool_free(first, h->data, 16);
    pool_free(first, h, sizeof(struct holder));
    return 2;
}
