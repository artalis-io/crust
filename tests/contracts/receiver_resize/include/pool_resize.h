#ifndef RR_POOL_RESIZE_H
#define RR_POOL_RESIZE_H
#include <stddef.h>
#include "pool.h"

/* M3: the pool's reallocation, with Keel's published kl_realloc contract (ee63966, R1-R4): `old_size`
   is the allocation's exact requested size; on failure NULL is returned and `ptr` stays valid and
   owned by the caller; on success `ptr` is released and the result is a fresh allocation of
   `new_size` bytes from the same instance. A zero `new_size` is outside the contract. */
void *pool_realloc(PoolAllocator *pool, void *ptr, size_t old_size, size_t new_size);
#endif
