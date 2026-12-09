#include "limited.h"

/* len rewritten, then read again: the entry relation no longer describes it. */
int pa_stale(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    (void)len;
    b->len = 0;
    size_t room = b->cap - b->len;
    return 0;
}
