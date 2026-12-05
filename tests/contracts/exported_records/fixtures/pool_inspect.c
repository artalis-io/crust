#include "factories.h"

/* A consumer that reads a member the composition does not carry as authoritative. */
void pool_inspect(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->len) b->max_size = 0;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
