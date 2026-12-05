#ifndef ER_FACTORIES_H
#define ER_FACTORIES_H
#include <stddef.h>
#include "pool.h"
#include "arena.h"

/* A callback table embedded as the first member of each container. */
struct vbase {
    int (*on_data)(struct vbase *self, const char *data, size_t len);
    void (*destroy)(struct vbase *self);
};

typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
} PoolBuf;

/* The other interface, with a different member order after the base. */
struct arena_buf {
    struct vbase base;
    size_t size;
    ArenaHandle *arena;
    char *bytes;
};

static inline int pool_valid(const PoolAllocator *p) { return p && p->tag; }
static inline int arena_valid(const ArenaHandle *a) { return a && a->id; }

#endif
