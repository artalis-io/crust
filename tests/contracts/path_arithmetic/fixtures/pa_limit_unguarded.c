#include "limited.h"

/* max_size - len without max_size > 0: the conditional relation is not active. */
int pa_limit_unguarded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->max_size - b->len)
        return -1;
    return 0;
}
