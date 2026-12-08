#include "containers.h"

/* Defect: installs the byte source as the owned child. */
int sig_bytes_installed(struct vbase *self, const char *data, size_t len)
{
    PoolBuf *b = (PoolBuf *)self;
    (void)len;
    b->data = (char *)data;
    return 0;
}
