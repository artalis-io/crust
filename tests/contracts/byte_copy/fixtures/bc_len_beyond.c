#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy of n bytes at len, then len += n + 1 (one byte beyond the copy). Synthetic. */
int bc_len_beyond(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len >= SIZE_MAX - br->len)
        return -1;
    if (len >= br->cap - br->len)
        return -1;
    memcpy(br->data + br->len, data, len);
    br->len += len + 1;
    return 0;
}
