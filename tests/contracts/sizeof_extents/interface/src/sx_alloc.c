#include "sx_alloc.h"

void *sx_malloc(SxAllocator *a, size_t size) {
    return a->malloc(a->ctx, size);
}

void sx_free(SxAllocator *a, void *ptr, size_t size) {
    if (!ptr) return;
    a->free(a->ctx, ptr, size);
}
