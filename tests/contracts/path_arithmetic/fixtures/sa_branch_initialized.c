#include "limited.h"

/* Assigned on one branch only, then read on both paths. */
int sa_branch_initialized(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t limit;
    if (len > 5)
        limit = len;
    if (limit > 3)
        return 1;
    return 0;
}
