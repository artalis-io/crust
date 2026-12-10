#include "limited.h"

/* A scalar local read before any assignment. */
int sa_uninitialized(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t limit;
    if (len > limit)
        return -1;
    return 0;
}
