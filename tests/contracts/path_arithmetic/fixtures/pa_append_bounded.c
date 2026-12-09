#include "limited.h"

/* The same prefix with the unlimited mode refused first: every addition is then bounded. */
int pa_append_bounded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (b->max_size < 1)
        return -2;
    if (b->max_size > 0 && len > b->max_size - b->len)
        return -1;
    if (len > b->cap - b->len) {
        size_t need = b->len + len;
        return 1;
    }
    return 0;
}
