#include "limited.h"

/* A 32-bit member is not size_t. */
int pa_narrow(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->small)
        return -1;
    return 0;
}
