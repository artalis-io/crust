#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

struct triple { int left, middle, right; };

int inspect_triple(void)
{
    struct triple *buf = malloc(sizeof *buf);
    if (!buf)
        return 0;
    buf->right = 17;
    buf->left = 29;
    buf->right = 37;
    int a = buf->right;
    int b = buf->left;
    free(buf);
    return b;
}
