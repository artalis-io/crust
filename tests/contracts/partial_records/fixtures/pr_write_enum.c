#include "partial.h"

/* A write of an unmodeled enum member. Synthetic. */
int pr_write_enum(PartBuf *br)
{
    br->mode = PR_BUSY;
    return 0;
}
