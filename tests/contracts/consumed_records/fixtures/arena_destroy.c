#include "containers.h"

void arena_destroy(struct vbase *self)
{
    struct arena_buf *b = (struct arena_buf *)self;
    if (!b->payload) {
        arena_put(b, sizeof(struct arena_buf), b->arena);
        return;
    }
    arena_put(b->payload, b->cap, b->arena);
    arena_put(b, sizeof(struct arena_buf), b->arena);
}
