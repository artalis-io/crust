#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct small {
    char tag;
    int value;
};

int char_member(void)
{
    struct small *s = malloc(sizeof(struct small));
    if (!s)
        return 0;
    s->value = 1;
    int v = s->value;
    free(s);
    return v;
}
