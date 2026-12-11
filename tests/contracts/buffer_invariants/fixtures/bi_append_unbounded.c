#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* An append bounded only against wrap. Synthetic; not production evidence. */
int bi_append_unbounded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len)
        return -1;
    br->len += len;
    return 0;
}
