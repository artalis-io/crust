#include "partial.h"

/* A read of an unmodeled enum member. Synthetic. */
int pr_read_enum(const PartBuf *br)
{
    if (br->mode == PR_BUSY)
        return -1;
    return 0;
}
