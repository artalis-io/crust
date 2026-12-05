#include "factories.h"

/* Consumer over the other interface: descriptor last, extent member `size`. */
void arena_dispose(struct vbase *self) {
    struct arena_buf *a = (struct arena_buf *)self;
    if (a->bytes)
        arena_put(a->bytes, a->size, a->arena);
    arena_put(a, sizeof(struct arena_buf), a->arena);
}
