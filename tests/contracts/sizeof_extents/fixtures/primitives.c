#include "sx_alloc.h"

/* Accept: primitive object types. */
int primitives(SxAllocator *allocator)
{
    long *number = sx_malloc(allocator, sizeof(long));
    if (!number)
        return 1;
    char **handle = sx_malloc(allocator, sizeof(char *));
    if (!handle) {
        sx_free(allocator, number, sizeof(long));
        return 2;
    }
    sx_free(allocator, handle, sizeof(char *));
    sx_free(allocator, number, sizeof(long));
    return 0;
}
