#ifndef DF_HOLDERS_H
#define DF_HOLDERS_H
#include "pool.h"
#include "arena.h"

/* Two same-typed descriptor members, an integer and an opaque data pointer. */
struct holder {
    PoolAllocator *alloc;
    int value;
    PoolAllocator *backup;
    void *opaque;
};

/* The other interface, with the descriptor member in the middle. */
struct box {
    long size;
    ArenaHandle *arena;
    char *name;
};
#endif
