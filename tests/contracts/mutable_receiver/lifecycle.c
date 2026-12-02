#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct item { int value, sibling; };

static int assign(struct item *receiver, int value)
{
    receiver->value = value;
    return value;
}

int lifecycle(void)
{
    struct item *p = malloc(sizeof *p);
    if (!p)
        return 0;
    p->value = 19;
    p->sibling = 11;
    int returned = assign(p, 23);
    int current = p->value;
    int sibling = p->sibling;
    free(p);
    return returned != 23 || current != 23 || sibling != 11;
}
