#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* A caller unit that itself defines an internal-linkage feed_impl: the binding never resolves a provider
   by name in the caller's (or any global) scope, only in its pinned unit. Synthetic. */
static int feed_impl(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    (void)len;
    return 0;
}

int (*const local_feed)(struct vbase *, const char *, size_t) = feed_impl;

int forward(struct vbase *self, const char *data, size_t len)
{
    if (self->feed(self, data, len) < 0)
        return -1;
    return 0;
}
