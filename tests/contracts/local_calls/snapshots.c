#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct item { int count; };
static int copy(int value) { int snapshot = value; return snapshot; }
static int fallback(int value) { return 7; }

int observed(void)
{
    struct item *item = malloc(sizeof *item);
    if (!item)
        return 0;
    item->count = 7;
    int a = copy(item->count);
    int b = fallback(a);
    free(item);
    return copy(b);
}
