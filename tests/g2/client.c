#include <stddef.h>

struct array_list;
typedef void (array_list_free_fn)(void *);
struct array_list *array_list_new2(array_list_free_fn *, int);
int array_list_shrink(struct array_list *, size_t);
void array_list_free(struct array_list *);

void use_list(array_list_free_fn *drop, int n)
{
    struct array_list *result = array_list_new2(drop, n);
    if (!result)
        return;
    array_list_shrink(result, 7);
    array_list_shrink(result, 1);
    array_list_shrink(result, 0);
    array_list_free(result);
}
