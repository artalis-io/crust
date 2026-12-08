#include "containers.h"

/* An exclusive receiver that empties its child, returning a status on each path. */
int sig_clear_status(struct vbase *self, const void *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    if (b->data) {
        pool_free(b->alloc, b->data, b->cap);
        b->data = NULL;
        return 1;
    }
    return 0;
}
