#include "limited.h"

/* len <= 2 * (len / 2) fails for odd len: half + half + 1 would be needed. Here the subtraction
   2 * (len / 2) - len is refused (it underflows for odd len). */
int sa_halves_rounded(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t back = 2 * (len / 2);
    size_t excess = back - len;
    return 0;
}
