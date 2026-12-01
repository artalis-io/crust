#include "crust.h"

struct Item { int value; };
CR_TRUST_CREATE struct Item *acquire(void);
CR_TRUST_DESTROY void release(struct Item *);
CR_TRUST_INSPECT void inspect(struct Item *);

static CR_VERIFIED CR_BORROW struct Item *select_backing(
    CR_BORROW struct Item *other, CR_LIFETIME_SOURCE struct Item *backing)
{
    return backing;
}

CR_VERIFIED void inspect_selected(void)
{
    CR_OWN struct Item *first = acquire();
    CR_OWN struct Item *second = acquire();
    CR_BORROW struct Item *view = select_backing(first, second);
    release(CR_MOVE(first));
    inspect(view);
    CR_END(view);
    release(CR_MOVE(second));
}
