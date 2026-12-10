#include <stdint.h>
#include "limited.h"

/* cap * 2 under cap <= SIZE_MAX / 2 + 1: one value too many. */
int sa_double_off_by_one(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    (void)len;
    if (b->cap <= SIZE_MAX / 2 + 1) {
        size_t twice = b->cap * 2;
        return 1;
    }
    return 0;
}
