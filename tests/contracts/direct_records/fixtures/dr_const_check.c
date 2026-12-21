#include "direct.h"

/* DC2: a const-qualified direct receiver, read only. Synthetic. */
int dr_const_check(const DirectBuf *br)
{
    if (br->len > br->cap)
        return -1;
    return 0;
}
