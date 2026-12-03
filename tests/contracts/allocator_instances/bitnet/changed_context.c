#include "bn_alloc.h"

/* Reject: the copied descriptor's context changes before release. */
int bn_changed_context(BnAllocator *alloc, BnAllocator *other)
{
    BnAllocator local = *alloc;
    void *buf = bn_malloc(&local, 16);
    if (!buf)
        return 1;
    local.ctx = other->ctx;
    bn_free(&local, buf, 16);
    return 0;
}
