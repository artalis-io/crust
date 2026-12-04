#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct handler {
    int id;
    int (*run)(int);
};

int callback_member(void)
{
    struct handler *h = malloc(sizeof(struct handler));
    if (!h)
        return 0;
    h->id = 1;
    int i = h->id;
    free(h);
    return i;
}
