#include "containers.h"

/* One further size_t formal, discarded; a void result. */
void sig_size_only(struct vbase *self, size_t len)
{
    (void)self;
    (void)len;
}
