#include "direct.h"

/* The formal designates another record type than the contract's container. Synthetic. */
int dr_other(OtherBuf *br)
{
    if (br->len > br->cap)
        return -1;
    return 0;
}
