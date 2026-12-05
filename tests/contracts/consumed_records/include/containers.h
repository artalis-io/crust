#ifndef CR_CONTAINERS_H
#define CR_CONTAINERS_H
#include "pool.h"
#include "arena.h"

/* A vtable-style base: the provider receives a pointer to it. */
struct vbase {
    int (*feed)(struct vbase *self, const char *data, size_t len);
    void (*destroy)(struct vbase *self);
};

/* Interface 1: anonymous container named by a typedef, base first. */
typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
} PoolBuf;

/* Interface 2: tagged container, members in another order. */
struct arena_buf {
    struct vbase base;
    size_t cap;
    ArenaHandle *arena;
    char *payload;
    int used;
};

/* The base is not the first member. */
typedef struct {
    size_t len;
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
    size_t cap;
} Misplaced;

/* The first member is a different base type. */
struct other_base { long tag; };
typedef struct {
    struct other_base base;
    PoolAllocator *alloc;
    char *data;
    size_t cap;
} Foreign;
#endif
