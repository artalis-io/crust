#include "limited.h"

typedef size_t span_t;

/* A named result declared through a typedef of size_t: the same canonical type. */
int pa_typedef_chain(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    span_t room = b->cap - b->len;
    if (len > room)
        return -1;
    return 0;
}
