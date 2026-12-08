#include "containers.h"

/* Unauthorized for a shared receiver: a member store, with a status. */
int sig_shared_store(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    b->len = 0;
    return 0;
}
