#include <stddef.h>
#include "pool.h"

/* A structurally identical container, declared separately in another translation
   unit: composition with a producer elsewhere must be refused. */
struct vbase {
    int (*on_data)(struct vbase *self, const char *data, size_t len);
    void (*destroy)(struct vbase *self);
};

typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
} PoolBuf;

void pool_twin(struct vbase *self) {
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
