#include "containers.h"

/* A size formal tested as a truth value: not a comparison, so no admitted condition. */
int sig_size_used(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len)
        return 1;
    return 0;
}
