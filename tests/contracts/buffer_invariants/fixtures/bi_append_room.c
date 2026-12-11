#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* An append bounded by the room test. Synthetic; not production evidence. */
int bi_append_room(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > br->cap - br->len)
        return -1;
    br->len += len;
    return 0;
}
