#include "arraylist.h"

void use_list(array_list_free_fn *drop, int n)
{
    struct array_list *result = array_list_new2(drop, n);
    if (!result)
        return;
    array_list_free(result);
}
