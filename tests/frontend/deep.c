#include "crust.h"

struct Alloc;
struct Buffer;
struct Reader { CR_OWN struct Buffer *data; };
CR_TRUST_ALLOC_TRY_CREATE struct Reader *reader_new(struct Alloc *a);
CR_TRUST_ALLOC_TRY_CREATE struct Buffer *buffer_new(struct Alloc *a);
CR_TRUST_ALLOC_DESTROY void reader_drop(struct Alloc *a, struct Reader *r);
CR_TRUST_ALLOC_DESTROY void buffer_drop(struct Alloc *a, struct Buffer *b);
CR_TRUST_ALLOC_DEEP_DESTROY void deep_drop(struct Alloc *outer, struct Alloc *inner, struct Reader *r);
CR_VERIFIED void release(CR_ALLOCATOR struct Alloc *outer, CR_ALLOCATOR struct Alloc *inner, int install) {
    CR_OWN struct Reader *r = reader_new(outer);
    if (!r) return;
    CR_OWN struct Buffer *buf = buffer_new(inner);
    if (!buf) {
        reader_drop(outer, CR_MOVE(r));
        return;
    }
    r->data = CR_MOVE(buf);
    if (install) {
        deep_drop(outer, inner, CR_MOVE(r));
        return;
    }
    deep_drop(outer, inner, CR_MOVE(r));
}
