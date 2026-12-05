#include "containers.h"

void double_release(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data) {
        pool_free(b->alloc, b->data, b->cap);
        pool_free(b->alloc, b->data, b->cap);
    }
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
