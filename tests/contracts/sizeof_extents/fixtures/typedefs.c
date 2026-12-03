#include "sx_alloc.h"

/* Accept: an anonymous record named only by a typedef, and a typedef of that typedef. */
typedef struct { long a; char b; } record;
typedef record alias;

int typedefs(SxAllocator *allocator)
{
    record *r = sx_malloc(allocator, sizeof(record));
    if (!r)
        return 1;
    sx_free(allocator, r, sizeof(alias));
    return 0;
}
