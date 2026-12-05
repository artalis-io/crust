#include "factories.h"

/* A consumer whose contract premises `len`, not `cap`, as the buffer's extent. */
void pool_dispose_len(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->len);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
