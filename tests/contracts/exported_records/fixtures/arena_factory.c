#include "factories.h"

static int arena_data(struct vbase *self, const char *data, size_t len) { (void)self; (void)data; (void)len; return 0; }
static void arena_drop(struct vbase *self) { (void)self; }

/* The other interface: descriptor last, extent member before the descriptor,
   a disequality test and a reversed comparison. */
struct vbase *arena_factory(ArenaHandle *arena, void *hint) {
    if (!arena_valid(arena))
        return NULL;
    struct arena_buf *a = arena_get(sizeof(struct arena_buf), arena);
    if (!a)
        return NULL;
    size_t limit = (size_t)hint;
    size_t want = 256;
    if (limit != 0 && limit < want)
        want = limit;
    a->base.destroy = arena_drop;
    a->base.on_data = arena_data;
    a->arena = arena;
    a->bytes = arena_get(want, arena);
    if (!a->bytes) {
        arena_put(a, sizeof(struct arena_buf), arena);
        return NULL;
    }
    a->size = want;
    return &a->base;
}
