#include "bn_alloc.h"

/* Two staging buffers from one bitnet.c allocator instance, the second
 * through a copy of a copy of the descriptor. Releases run in acquisition
 * order through different descriptor storage. */
int staged_pair(BnAllocator *alloc)
{
    BnAllocator local = *alloc;
    void *logits = bn_malloc(&local, 64);
    if (!logits)
        return 1;
    BnAllocator again = local;
    void *tokens = bn_malloc(&again, 24);
    if (!tokens) {
        bn_free(alloc, logits, 64);
        return 2;
    }
    bn_free(&again, logits, 64);
    bn_free(&local, tokens, 24);
    return 0;
}
