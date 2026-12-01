#include <stddef.h>

void *acquire_bytes(size_t);
void release_bytes(void *);

struct collection {
    size_t count;
    size_t offset;
    void **elements;
};

struct collection *make_collection(size_t n)
{
    if (n < 2) return NULL;
    if (n > 65536) return NULL;
    struct collection *p = acquire_bytes(sizeof(*p));
    if (!p) return NULL;
    size_t requested = n + 1;
    p->elements = acquire_bytes(requested * sizeof(void *));
    if (!p->elements) {
        release_bytes(p);
        return NULL;
    }
    p->count = requested;
    requested = n;
    p->offset = requested * sizeof(void *);
    return p;
}

int keep_collection(struct collection *p, size_t n)
{
    (void)p;
    (void)n;
    return 0;
}

void drop_collection(struct collection *p)
{
    release_bytes(p->elements);
    release_bytes(p);
}
