#include "crust.h"
struct Item;
CR_TRUST_CREATE struct Item *create(void);
CR_TRUST_DESTROY void destroy(struct Item *p);
CR_VERIFIED void differing(void) {
    CR_OWN struct Item *p = create();
#ifdef CRUST_ANALYSIS
    destroy(CR_MOVE(p));
#endif
}
