#include "limited.h"

/* A constant assigned, then scaled. */
int sa_constant(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t step;
    step = 64;
    if (len > step * 4)
        return -1;
    return 0;
}
