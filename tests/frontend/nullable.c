#include "crust.h"
struct Item;
CR_TRUST_TRY_CREATE struct Item *try_create(void);
CR_TRUST_INSPECT void inspect(struct Item *p);
CR_TRUST_DESTROY void drop(struct Item *p);
CR_VERIFIED void run(void) {
    CR_OWN struct Item *p = try_create();
    if (!p) return;
    inspect(p);
    drop(CR_MOVE(p));
}
