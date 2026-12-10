#include "limited.h"

/* cap * 2 with no bound on cap: may wrap. */
int sa_double_unguarded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    (void)len;
    size_t twice = b->cap * 2;
    return 0;
}
