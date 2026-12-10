#include "limited.h"

/* x is bounded, then reassigned to cap: the old bound does not describe x any more. */
int sa_stale(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    size_t x = len;
    if (x > 10)
        return -1;
    x = b->cap;
    size_t twice = x * 2;
    return 0;
}
