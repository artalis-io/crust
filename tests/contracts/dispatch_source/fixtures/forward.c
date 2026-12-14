#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* The caller unit: one indirect call through the receiver's own interface slot, its result tested
   against 0 (the shape of Keel ee63966 on_body's forwarding). Synthetic; not production evidence. */
int forward(struct vbase *self, const char *data, size_t len)
{
    if (self->feed(self, data, len) < 0)
        return -1;
    return 0;
}
