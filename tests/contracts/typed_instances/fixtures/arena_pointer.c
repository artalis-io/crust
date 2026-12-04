#include "arena.h"
#include "records.h"

int arena_pointer(ArenaHandle *arena)
{
    struct counter *c = arena_get(sizeof(struct counter), arena);
    if (!c)
        return 0;
    c->name = NULL;
    int named = c->name != NULL;
    arena_put(c, sizeof(struct counter), arena);
    return named;
}
