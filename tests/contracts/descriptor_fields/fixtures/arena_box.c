#include "holders.h"

int arena_box(ArenaHandle *arena)
{
    struct box *b = arena_get(sizeof(struct box), arena);
    if (!b)
        return 0;
    b->name = NULL;
    b->arena = arena;
    b->size = 9;
    arena_put(b, sizeof(struct box), b->arena);
    return 9;
}
