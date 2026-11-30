#include "crust.h"
struct Item { int value; };
CR_TRUST_CREATE struct Item *create(void);
CR_TRUST_DESTROY void destroy(struct Item *p);
CR_TRUST_INSPECT void inspect(struct Item *p);
CR_VERIFIED void consume(int done) {
    CR_OWN struct Item *p = create();
    CR_OWN struct Item *q = CR_MOVE(p);
    if (done) {
        destroy(CR_MOVE(q));
        return;
    }
    inspect(q);
    destroy(CR_MOVE(q));
}
