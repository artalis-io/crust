#include "containers.h"

/* Defect: releases the lent record (and its child), which the caller still owns. */
void pool_release_record(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
