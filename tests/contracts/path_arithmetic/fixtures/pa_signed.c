#include "limited.h"

/* A conversion to a signed type is not a size_t operand. */
int pa_signed(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if ((long)len > 3)
        return 1;
    return 0;
}
