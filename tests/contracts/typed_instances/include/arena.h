#ifndef TI_ARENA_H
#define TI_ARENA_H
#include <stddef.h>

/* Synthetic allocator interface 2: descriptor last, base first on release. */
typedef struct ArenaHandle {
    long id;
} ArenaHandle;

void *arena_get(size_t bytes, ArenaHandle *arena);
void arena_put(void *base, size_t bytes, ArenaHandle *arena);

#endif
