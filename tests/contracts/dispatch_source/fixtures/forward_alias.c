#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* The receiver through a local alias (an access path outside L3c: refused). Synthetic. */
int forward(struct vbase *self, const char *data, size_t len)
{
    struct vbase *r = self;
    if (r->feed(r, data, len) < 0)
        return -1;
    return 0;
}
