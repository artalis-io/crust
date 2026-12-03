#include "bn_alloc.h"

/* Reject: release size differs from the captured extent. */
int bn_wrong_size(BnAllocator *alloc)
{
    void *buf = bn_malloc(alloc, 64);
    if (!buf)
        return 1;
    bn_free(alloc, buf, 24);
    return 0;
}
