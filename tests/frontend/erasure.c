#include "crust.h"

struct resource { int counter; };
static int calls;
static struct resource object;
static struct resource *obtain(void) { ++calls; return &object; }
#define FORWARD_MOVE(x) CR_MOVE(x)
#define FORWARD_END(x) CR_END(x)
int main(void)
{
    CR_OWN struct resource *p = FORWARD_MOVE(obtain());
    if (calls != 1 || p != &object) return 1;
    volatile int observable = 7;
    FORWARD_END(observable++);
    FORWARD_END(obtain());
    if (calls != 1 || observable != 7) return 2;
    int cells[2] = {3, 5};
    int *array = CR_MOVE(cells);
    struct resource *(*function)(void) = CR_MOVE(obtain);
    CR_MOVE(p) = 0;
    return array[1] != 5 || function() != &object || calls != 2 || p != 0;
}
