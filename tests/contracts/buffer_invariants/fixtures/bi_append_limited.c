#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* The length guard and the limit test, then an append (Keel lines 15-19 and 40). Synthetic; not production evidence. */
int bi_append_limited(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (br->max_size > 0 && len > br->max_size - br->len)
        return -1;
    br->len += len;
    return 0;
}
