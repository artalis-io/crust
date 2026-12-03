#include "sx_alloc.h"

/* Accept: a record whose size differs between the qualified targets
 * (long double is 8 bytes on arm64 macOS and 16 on x86-64 Linux). */
struct wide { char c; long double x; };

int target_layout(SxAllocator *allocator)
{
    struct wide *w = sx_malloc(allocator, sizeof(struct wide));
    if (!w)
        return 1;
    sx_free(allocator, w, sizeof(struct wide));
    return 0;
}
