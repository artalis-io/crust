#include "crust.h"
struct resource;
CR_TRUST_DESTROY void dispose(struct resource *);
CR_VERIFIED void release_one(CR_OWN struct resource *value) {
    dispose(value);
}
