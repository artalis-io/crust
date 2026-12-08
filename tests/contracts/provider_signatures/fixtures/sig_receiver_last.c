#include "containers.h"

/* The receiver is not the first formal. */
int sig_receiver_last(const char *data, size_t len, struct vbase *self)
{
    (void)self;
    (void)data;
    (void)len;
    return 0;
}
