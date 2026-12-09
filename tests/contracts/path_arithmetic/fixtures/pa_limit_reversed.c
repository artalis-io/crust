#include "limited.h"

/* The guard after the difference it protects: && evaluates left to right. */
int pa_limit_reversed(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->max_size - b->len && b->max_size > 0)
        return -1;
    return 0;
}
