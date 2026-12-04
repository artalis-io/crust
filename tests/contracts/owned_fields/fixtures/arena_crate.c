#include "owners.h"

int arena_crate(ArenaHandle *arena)
{
    struct crate *c = arena_get(sizeof(struct crate), arena);
    if (!c)
        return 0;
    c->arena = arena;
    c->count = 8;
    c->payload = arena_get(32, c->arena);
    if (!c->payload) {
        arena_put(c, sizeof(struct crate), arena);
        return 0;
    }
    arena_put(c->payload, 32, c->arena);
    arena_put(c, sizeof(struct crate), arena);
    return 8;
}
