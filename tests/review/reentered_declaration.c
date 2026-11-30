#include "crust.h"
struct Item;
CR_TRUST_CREATE struct Item *create(void);
CR_TRUST_DESTROY void destroy(struct Item *p);
CR_VERIFIED void reenter(void) {
    goto initialize;
declaration:
    {}
    CR_OWN struct Item *p;
    destroy(CR_MOVE(p));
    return;
initialize:
    p = create();
    goto declaration;
}
