#include "containers.h"

/* The byte source is not const. */
int sig_mutable_bytes(struct vbase *self, char *data, size_t len)
{
    (void)self;
    (void)data;
    (void)len;
    return 0;
}
