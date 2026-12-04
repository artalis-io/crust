#ifndef OF_OWNERS_H
#define OF_OWNERS_H
#include "pool.h"
#include "arena.h"

/* Two same-typed owned members beside a descriptor and an integer member. */
struct holder {
    PoolAllocator *alloc;
    long size;
    char *data;
    char *spare;
};

/* The other interface, with the owned member first. */
struct crate {
    char *payload;
    ArenaHandle *arena;
    int count;
};
#endif
