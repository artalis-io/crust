#include "containers.h"

/* Defect: releases the owned child without restoring the record's invariant. */
void pool_release_child(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
}
