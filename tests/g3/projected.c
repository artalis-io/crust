typedef __SIZE_TYPE__ size_t;
void *allocate(size_t);
void release(void *);
struct handle { int reserved; };
struct owner {
    struct handle base;
    void **items;
    size_t count;
};

struct handle *create(void)
{
    struct owner *p = allocate(sizeof(struct owner));
    if (!p) return 0;
    p->count = 1;
    p->items = allocate(p->count * sizeof(void *));
    if (!p->items) {
        release(p);
        return 0;
    }
    return &p->base;
}

int update(struct handle *h, size_t count)
{
    struct owner *p = (struct owner *)h;
    (void)p;
    (void)count;
    return 0;
}

void discard(struct handle *h)
{
    struct owner *p = (struct owner *)h;
    release(p->items);
    release(p);
}
