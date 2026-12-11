/* The pool's reallocation for the concrete runs, under the published contract (R1-R4): a fresh block
 * of new_size bytes from the same pool, the first min(old_size, new_size) bytes copied, and the
 * original released with old_size, whose exactness the pool's release checks. A failed acquisition
 * (injected with ti_fail_acquisition) returns NULL and leaves the original untouched. A zero new_size
 * is outside the contract and aborts the run. A request no allocation can satisfy (beyond 2^40 bytes)
 * fails as an allocator's would, returning NULL: the shared harness allocator would otherwise round
 * it up with wrap. */
#include "pool_resize.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *pool_realloc(PoolAllocator *pool, void *ptr, size_t old_size, size_t new_size) {
    if (new_size == 0) {
        fprintf(stderr, "zero-size reallocation\n");
        exit(4);
    }
    if (new_size > ((size_t)1 << 40)) return NULL;
    void *fresh = pool_alloc(pool, new_size);
    if (!fresh) return NULL;
    memcpy(fresh, ptr, old_size < new_size ? old_size : new_size);
    pool_free(pool, ptr, old_size);
    return fresh;
}
