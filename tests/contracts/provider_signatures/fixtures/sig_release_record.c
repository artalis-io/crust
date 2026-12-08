#include "containers.h"

/* Defect: releases the lent record before returning a status. */
int sig_release_record(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
    return 0;
}
