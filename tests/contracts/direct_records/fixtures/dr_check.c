#include "direct.h"

/* A shared reader of a direct record: the length relation, read only. Synthetic. */
int dr_check(DirectBuf *br)
{
    if (br->len > br->cap)
        return -1;
    return 0;
}
