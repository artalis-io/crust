/* Synthetic allocator-instance interface for the sizeof-extent qualification.
 * It mirrors the shape of a bring-your-own allocator vtable and is independent
 * of every production project. */
#ifndef SX_ALLOC_H
#define SX_ALLOC_H
#include <stddef.h>

typedef struct {
    void *(*malloc)(void *ctx, size_t size);
    void *(*realloc)(void *ctx, void *ptr, size_t old_size, size_t new_size);
    void  (*free)(void *ctx, void *ptr, size_t size);
    void *ctx;
} SxAllocator;

void *sx_malloc(SxAllocator *a, size_t size);
void  sx_free(SxAllocator *a, void *ptr, size_t size);
#endif
