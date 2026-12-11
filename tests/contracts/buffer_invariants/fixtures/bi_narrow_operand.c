#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* A compound addition of an unsigned int member. Synthetic; not production evidence. */
int bi_narrow_operand(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (br->small > br->cap - br->len)
        return -1;
    br->len += br->small;
    return 0;
}
