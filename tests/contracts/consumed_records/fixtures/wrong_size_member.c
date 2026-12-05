#include "containers.h"

void wrong_size_member(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->len);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
