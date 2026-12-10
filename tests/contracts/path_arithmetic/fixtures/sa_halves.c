#include "limited.h"

/* Truncating division: 2 * (len / 2) never exceeds len (len / 2 is the exact quotient). */
int sa_halves(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t half = len / 2;
    size_t back = 2 * half;
    if (back > len)
        return -1;
    return 0;
}
