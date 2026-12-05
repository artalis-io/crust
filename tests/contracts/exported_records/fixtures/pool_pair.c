#include "factories.h"

/* A producer and its consumers in one configured translation unit. */

static int pair_data(struct vbase *self, const char *data, size_t len) { (void)self; (void)data; (void)len; return 0; }
static void pair_drop(struct vbase *self) { (void)self; }

/* The construction shape of a buffer reader: validity check, record, limit
   from an opaque input, bounded initial capacity, callbacks, owned buffer. */
struct vbase *pool_pair_make(PoolAllocator *alloc, const void *req, void *user_data) {
    if (!pool_valid(alloc)) return NULL;
    (void)req;
    PoolBuf *b = pool_alloc(alloc, sizeof(PoolBuf));
    if (!b) return NULL;
    size_t limit = (size_t)user_data;
    size_t first = 64;
    if (limit > 0 && first > limit)
        first = limit;
    b->base.on_data = pair_data;
    b->base.destroy = pair_drop;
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


/* Consumer: releases a PoolBuf built by a factory, through its first member. */
void pool_pair_dispose(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}


/* A consumer whose contract premises `len`, not `cap`, as the buffer's extent. */
void pool_pair_dispose_len(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->len);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
