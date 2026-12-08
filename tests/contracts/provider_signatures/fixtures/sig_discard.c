#include "containers.h"

/* M2a: a borrowed receiver with a byte source and a size, returning int literals. */
int sig_discard(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    (void)len;
    return 0;
}
