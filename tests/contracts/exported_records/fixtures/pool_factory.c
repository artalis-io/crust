#include "factories.h"

static int pool_data(struct vbase *self, const char *data, size_t len) { (void)self; (void)data; (void)len; return 0; }
static void pool_drop(struct vbase *self) { (void)self; }

/* The construction shape of a buffer reader: validity check, record, limit
   from an opaque input, bounded initial capacity, callbacks, owned buffer. */
struct vbase *pool_factory(PoolAllocator *alloc, const void *req, void *user_data) {
    if (!pool_valid(alloc)) return NULL;
    (void)req;
    PoolBuf *b = pool_alloc(alloc, sizeof(PoolBuf));
    if (!b) return NULL;
    size_t limit = (size_t)user_data;
    size_t first = 64;
    if (limit > 0 && first > limit)
        first = limit;
    b->base.on_data = pool_data;
    b->base.destroy = pool_drop;
    b->alloc = alloc;
    b->data = pool_alloc(alloc, first);
    if (!b->data) {
        pool_free(alloc, b, sizeof(PoolBuf));
        return NULL;
    }
    b->len = 0;
    b->cap = first;
    b->max_size = limit;
    return &b->base;
}
