#include "limited.h"

/* cap - len, established by the entry relation len <= cap. */
int pa_room(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->cap - b->len)
        return -1;
    return 0;
}
