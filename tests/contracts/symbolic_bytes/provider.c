#include <stddef.h>

void *acquire_bytes(size_t);
void release_bytes(void *);

struct collection {
    size_t count;
    size_t length;
    unsigned char *elements;
};

struct collection *make_collection(size_t n, size_t index)
{
    if (n < 2) return NULL;
    if (index >= 2) return NULL;
    struct collection *p = acquire_bytes(sizeof(*p));
    if (!p) return NULL;
    p->elements = acquire_bytes(n);
    if (!p->elements) {
        release_bytes(p);
        return NULL;
    }
    p->count = n;
    p->elements[(size_t)0] = 17;
    p->elements[(size_t)1] = 29;
    p->elements[index] = 41;
    (void)p->elements[index];
    p->length = index;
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
