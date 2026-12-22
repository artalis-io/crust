#include "partial.h"

/* A const shared reader of a record with unmodeled members (tracked fields only). Synthetic. */
int pr_check(const PartBuf *br)
{
    if (br->len > br->cap)
        return -1;
    return 0;
}
