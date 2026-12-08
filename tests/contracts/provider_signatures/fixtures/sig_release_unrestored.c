#include "containers.h"

/* Defect: a return (result 1) leaves the child released and the member dangling. */
int sig_release_unrestored(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    if (b->data) {
        pool_free(b->alloc, b->data, b->cap);
        return 1;
    }
    return 0;
}
