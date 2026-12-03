#include "sx_alloc.h"

/* Refuse: a GNU empty record has size zero, which is not a positive extent. */
struct empty {};

int empty_record(SxAllocator *allocator)
{
    void *p = sx_malloc(allocator, sizeof(struct empty));
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(struct empty));
    return 0;
}
