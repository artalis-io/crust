#include "crust.h"

struct Alloc;
struct Reader;
struct Data;
CR_TRUST_ALLOC_TRY_CREATE struct Reader *reader_new(struct Alloc *a);
CR_TRUST_ALLOC_TRY_CREATE struct Data *data_new(struct Alloc *a);
CR_TRUST_ALLOC_DESTROY void reader_drop(struct Alloc *a, struct Reader *r);
CR_TRUST_ALLOC_DESTROY void data_drop(struct Alloc *a, struct Data *d);

CR_VERIFIED void cleanup(CR_ALLOCATOR struct Alloc *a, CR_ALLOCATOR struct Alloc *b) {
    CR_OWN struct Reader *r = reader_new(a);
    if (!r) return;
    CR_OWN struct Data *d = data_new(b);
    if (!d) {
        reader_drop(a, CR_MOVE(r));
        return;
    }
    CR_OWN struct Data *last = CR_MOVE(d);
    data_drop(b, CR_MOVE(last));
    reader_drop(a, CR_MOVE(r));
}
