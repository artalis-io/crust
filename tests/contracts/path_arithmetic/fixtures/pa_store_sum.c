#include "limited.h"

/* A checked sum stored back into len (no exit guarantee about len is claimed). */
int pa_store_sum(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->cap - b->len)
        return -1;
    size_t total = b->len + len;
    b->len = total;
    return 0;
}
