typedef __SIZE_TYPE__ size_t;
struct handle;
struct handle *create(void);
int update(struct handle *, size_t);
void discard(struct handle *);

void client(void)
{
    struct handle *h = create();
    if (!h) return;
    struct handle *moved = h;
    update(moved, 2);
    discard(moved);
}
