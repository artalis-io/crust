#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct pair {
    int *first;
    int *second;
};

static void release_first(struct pair *receiver)
{
    free(receiver->first);
    return;
}

int lifecycle(void)
{
    struct pair *p = malloc(sizeof *p);
    if (!p)
        return 0;
    p->first = malloc(sizeof *p->first);
    if (!p->first) {
        free(p);
        return 0;
    }
    p->second = malloc(sizeof *p->second);
    if (!p->second) {
        free(p->first);
        free(p);
        return 0;
    }
    *p->second = 11;
    release_first(p);
    int sibling = *p->second;
    free(p->second);
    free(p);
    return sibling != 11;
}
