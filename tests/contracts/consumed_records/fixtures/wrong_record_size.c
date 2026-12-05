#include "containers.h"

void wrong_record_size(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, 40);
}
