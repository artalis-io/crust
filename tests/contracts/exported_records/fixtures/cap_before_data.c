#include "factories.h"

static int pool_data(struct vbase *self, const char *data, size_t len) { (void)self; (void)data; (void)len; return 0; }
static void pool_drop(struct vbase *self) { (void)self; }

/* Rejected: the capacity is stored before the buffer is installed. */
struct vbase *cap_before_data(PoolAllocator *alloc, const void *req, void *user_data) {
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
    b->cap = first;
    b->data = pool_alloc(alloc, first);
    if (!b->data) {
        pool_free(alloc, b, sizeof(PoolBuf));
        return NULL;
    }
    b->len = 0;
    b->max_size = limit;
    return &b->base;
}
