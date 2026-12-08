#include "containers.h"

/* A formal the contract does not declare. */
int sig_extra_formal(struct vbase *self, const char *data, size_t len, size_t extra)
{
    (void)self;
    (void)data;
    (void)len;
    (void)extra;
    return 0;
}
