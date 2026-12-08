#include "containers.h"

/* Defect: releases the byte source (no ownership is established). */
int sig_bytes_freed(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_free(b->alloc, (void *)data, len);
    return 0;
}
