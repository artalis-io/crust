#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* An unguarded append (may wrap). Synthetic; not production evidence. */
int bi_append_overflow(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    br->len += len;
    return 0;
}
