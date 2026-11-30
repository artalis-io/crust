#include "crust.h"
struct Interface { int tag; };
struct Wrapper { CR_INTERFACE struct Interface base; int state; };
CR_TRUST_TRY_CREATE struct Wrapper *make_wrapper(void);
CR_TRUST_DESTROY void free_wrapper(struct Wrapper *w);
CR_TRUST_INSPECT void inspect(struct Interface *i);
CR_TRUST_MUTATE void update(struct Interface *i);
CR_VERIFIED void run(void) {
    CR_OWN struct Wrapper *owner = make_wrapper();
    if (!owner) return;
    CR_BORROW struct Interface *first = &owner->base;
    CR_BORROW struct Interface *second = &owner->base;
    inspect(first);
    CR_END(second);
    CR_END(first);
    CR_MUT struct Interface *editor = &owner->base;
    update(editor);
    CR_END(editor);
    free_wrapper(CR_MOVE(owner));
}
