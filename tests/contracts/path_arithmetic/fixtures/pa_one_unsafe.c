#include "limited.h"

/* Two safe paths and one that may wrap. */
int pa_one_unsafe(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len <= b->cap - b->len) {
        size_t a = b->len + len;
        return 1;
    }
    if (b->max_size > 0 && len <= b->max_size - b->len) {
        size_t c = b->len + len;
        return 2;
    }
    size_t d = b->len + len;
    return 0;
}
