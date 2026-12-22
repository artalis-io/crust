#include "partial.h"

/* A whole-record copy out of the receiver. Synthetic. */
int pr_copy(PartBuf *br)
{
    PartBuf snapshot = *br;
    if (snapshot.len > snapshot.cap)
        return -1;
    return 0;
}
