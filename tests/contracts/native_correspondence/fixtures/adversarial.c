/* N3 adversarial sources: constructs outside the admitted subset, exploration
 * limit exhaustion, and descriptor and pointer forms. Each function is checked
 * against the graph of `donor` (an admitted function of this unit): the source
 * analysis runs, and refuses, before the graph is read. Synthetic; never
 * evidence. */
#include "pool.h"
#include "records.h"

PoolAllocator shared_pool;

int donor(PoolAllocator *pool)
{
    char *b = pool_alloc(pool, 8);
    if (!b)
        return 0;
    pool_free(pool, b, 8);
    return 1;
}

/* Thirteen acquisition outcomes on one path: beyond the exploration limit. */
int exhaust(PoolAllocator *pool)
{
    char *a0 = pool_alloc(pool, 8);
    char *a1 = pool_alloc(pool, 8);
    char *a2 = pool_alloc(pool, 8);
    char *a3 = pool_alloc(pool, 8);
    char *a4 = pool_alloc(pool, 8);
    char *a5 = pool_alloc(pool, 8);
    char *a6 = pool_alloc(pool, 8);
    char *a7 = pool_alloc(pool, 8);
    char *a8 = pool_alloc(pool, 8);
    char *a9 = pool_alloc(pool, 8);
    char *a10 = pool_alloc(pool, 8);
    char *a11 = pool_alloc(pool, 8);
    char *a12 = pool_alloc(pool, 8);
    return 0;
}

/* Twelve: at the limit, explored. */
int at_limit(PoolAllocator *pool)
{
    char *a0 = pool_alloc(pool, 8);
    char *a1 = pool_alloc(pool, 8);
    char *a2 = pool_alloc(pool, 8);
    char *a3 = pool_alloc(pool, 8);
    char *a4 = pool_alloc(pool, 8);
    char *a5 = pool_alloc(pool, 8);
    char *a6 = pool_alloc(pool, 8);
    char *a7 = pool_alloc(pool, 8);
    char *a8 = pool_alloc(pool, 8);
    char *a9 = pool_alloc(pool, 8);
    char *a10 = pool_alloc(pool, 8);
    char *a11 = pool_alloc(pool, 8);
    return 0;
}

int loop(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    while (t)
        t->first = 1;
    return 0;
}

int branch_switch(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    switch (t ? 1 : 0) {
    default:
        break;
    }
    return 0;
}

int jump(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    goto out;
out:
    return 0;
}

int other_call(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    donor(pool);
    return 0;
}

int value_comparison(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    int c = t->first != 3;
    pool_free(pool, t, sizeof(struct twin));
    return c;
}

int scalar_assignment(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    int c = t->first;
    c = 2;
    pool_free(pool, t, sizeof(struct twin));
    return c;
}

int pointer_operand(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->spare = (void *)pool;
    pool_free(pool, t, sizeof(struct twin));
    return 1;
}

int released_difference(PoolAllocator *pool)
{
    char *b = pool_alloc(pool, 16);
    if (!b)
        return 0;
    pool_free(pool, b - 1, 16);
    return 1;
}

int released_typed_displacement(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    pool_free(pool, t + 1, sizeof(struct twin));
    return 1;
}

int global_descriptor(PoolAllocator *pool)
{
    char *b = pool_alloc(&shared_pool, 8);
    if (!b)
        return 0;
    pool_free(&shared_pool, b, 8);
    return 1;
}

int descriptor_copy(PoolAllocator *pool)
{
    PoolAllocator local = *pool;
    char *b = pool_alloc(&local, 8);
    if (!b)
        return 0;
    pool_free(&local, b, 8);
    return 1;
}

int descriptor_write(PoolAllocator *pool, PoolAllocator *spare)
{
    char *b = pool_alloc(pool, 8);
    if (!b)
        return 0;
    spare->tag = 3;
    pool_free(pool, b, 8);
    return 1;
}

int descriptor_exposes(PoolAllocator *pool, PoolAllocator *spare)
{
    char *b = pool_alloc(pool, 8);
    if (!b)
        return 0;
    spare->tag = (int)(long)b;
    pool_free(pool, b, 8);
    return 1;
}

int descriptor_place(PoolAllocator *pool)
{
    PoolAllocator local = *pool;
    PoolAllocator *p = &local;
    *p = *pool;
    return 0;
}
