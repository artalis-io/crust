#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* Two return paths, one appending past the capacity. Synthetic; not production evidence. */
int bi_two_returns(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (len > br->cap - br->len) {
        br->len += len;
        return 1;
    }
    br->len += len;
    return 0;
}
