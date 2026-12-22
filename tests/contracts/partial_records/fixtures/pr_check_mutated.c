#include "partial.h"

/* pr_check with its comparison changed (>= for >): a coordinated source corruption that lowering admits; the genuine
   graph of pr_check is kept. Synthetic. */
int pr_check(const PartBuf *br)
{
    if (br->len >= br->cap)
        return -1;
    return 0;
}
