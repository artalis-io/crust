#include "containers.h"

/* A consumed record provider with further formals and an int result. */
int sig_consumed_status(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
    return 0;
}
