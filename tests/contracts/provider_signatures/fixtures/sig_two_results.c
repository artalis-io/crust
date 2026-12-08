#include "containers.h"

/* Multiple returns with different literal results. */
int sig_two_results(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)data;
    (void)len;
    if (b->data)
        return 1;
    return 0;
}
