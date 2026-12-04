#ifndef TI_POOL_H
#define TI_POOL_H
#include <stddef.h>

/* Synthetic allocator interface 1: descriptor first. */
typedef struct PoolAllocator {
    int tag;
} PoolAllocator;

void *pool_alloc(PoolAllocator *pool, size_t size);
void pool_free(PoolAllocator *pool, void *base, size_t size);

#endif
