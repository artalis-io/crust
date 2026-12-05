#include "factories.h"

static int fixed_data(struct vbase *self, const char *data, size_t len) { (void)self; (void)data; (void)len; return 0; }
static void fixed_drop(struct vbase *self) { (void)self; }

/* No converted input: a fixed capacity, two discarded formals. */
struct vbase *pool_fixed(PoolAllocator *alloc, const void *req, void *unused) {
    (void)unused;
    if (!pool_valid(alloc)) return NULL;
    (void)req;
    PoolBuf *b = pool_alloc(alloc, sizeof(PoolBuf));
    if (!b) return NULL;
    size_t first = 32;
    b->base.on_data = fixed_data;
    b->base.destroy = fixed_drop;
    b->alloc = alloc;
    b->data = pool_alloc(alloc, first);
    if (!b->data) {
        pool_free(alloc, b, sizeof(PoolBuf));
        return NULL;
    }
    b->len = 0;
    b->cap = first;
    b->max_size = first;
    return &b->base;
}
