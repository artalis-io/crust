#include "partial.h"

/* Paired with a forged graph that places the cap load at mode's offset. */
int pr_check(const PartBuf *br)
{
    if (br->cap > br->len)
        return -1;
    return 0;
}
