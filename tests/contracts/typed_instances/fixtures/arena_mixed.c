#include "arena.h"
#include "records.h"

int arena_mixed(ArenaHandle *arena)
{
    struct counter *c = arena_get(sizeof(struct counter), arena);
    if (!c)
        return 0;
    c->name = NULL;
    c->count = 6;
    c->flags = 2;
    int n = c->count;
    arena_put(c, sizeof(struct counter), arena);
    return n;
}
