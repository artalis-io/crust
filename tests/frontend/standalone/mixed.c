#include "crust.h"
CR_TRUST_DESTROY void leaf(unsigned tag, CR_BORROW void *observed,
                           CR_OWN void *first, CR_OWN void *second);
CR_VERIFIED void release_pair(unsigned tag, CR_OWN void *left, CR_BORROW void *view,
                              CR_OWN void *right, int branch) {
    if (branch) {
        leaf(tag, view, left, right);
        return;
    }
    leaf(tag, view, right, left);
}
