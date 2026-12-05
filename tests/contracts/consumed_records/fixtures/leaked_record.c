#include "containers.h"

void leaked_record(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
}
