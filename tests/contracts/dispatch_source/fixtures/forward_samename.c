#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* A caller named like the provider it dispatches to (unit A's internal feed_impl): the contract rows of the
   two would carry one name, which no scope can disambiguate (refused). Synthetic. */
int feed_impl(struct vbase *self, const char *data, size_t len)
{
    if (self->feed(self, data, len) < 0)
        return -1;
    return 0;
}
