#include "pool.h"
#include "records.h"

/* Released through a different allocator instance than the acquiring one. */
int wrong_instance(PoolAllocator *pool, PoolAllocator *other)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    int f = t->first;
    pool_free(other, t, sizeof(struct twin));
    return f;
}
