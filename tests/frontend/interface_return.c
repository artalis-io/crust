#include "crust.h"

struct Interface { int tag; };
struct Wrapper { CR_INTERFACE struct Interface base; int state; };
struct Allocator;
CR_TRUST_ALLOC_TRY_CREATE struct Wrapper *create(struct Allocator *a);

CR_RETURN_INTERFACE struct Interface *new_interface(CR_ALLOCATOR struct Allocator *a) {
    CR_OWN struct Wrapper *wrapper = create(a);
    if (!wrapper) return 0;
    return &wrapper->base;
}
