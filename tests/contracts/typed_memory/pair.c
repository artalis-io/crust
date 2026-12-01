#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct pair { int first, second; };

int inspect_pair(void)
{
    struct pair *p = malloc(sizeof(struct pair));
    if (!p)
        return 0;
    p->first = 19;
    p->second = 11;
    p->first = 23;
    int a = p->first;
    int b = p->second;
    free(p);
    return a;
}
