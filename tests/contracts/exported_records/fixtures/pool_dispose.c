#include "factories.h"

/* Consumer: releases a PoolBuf built by a factory, through its first member. */
void pool_dispose(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
