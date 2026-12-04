#include "owners.h"

int local_after_install(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    char *buffer = pool_alloc(pool, 16);
    if (!buffer) {
        pool_free(pool, h, sizeof(struct holder));
        return 0;
    }
    h->data = buffer;
    pool_free(pool, buffer, 16);
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
