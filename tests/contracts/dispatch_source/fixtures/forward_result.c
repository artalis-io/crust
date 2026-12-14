#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* The dispatch's result stored and returned: outside the admitted result use (a test against an int
   literal, or discarded), refused. Synthetic. */
int forward(struct vbase *self, const char *data, size_t len)
{
    int r = self->feed(self, data, len);
    return r;
}
