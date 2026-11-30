#include "crust.h"

struct Allocator;
struct Buffer;
struct Reader {
    CR_OWN struct Buffer *data;
};

CR_TRUST_ALLOC_TRY_CREATE struct Reader *new_reader(struct Allocator *a);
CR_TRUST_ALLOC_TRY_CREATE struct Buffer *new_buffer(struct Allocator *a);
CR_TRUST_ALLOC_DESTROY void free_reader(struct Allocator *a, struct Reader *r);
CR_TRUST_ALLOC_DESTROY void free_buffer(struct Allocator *a, struct Buffer *b);

CR_VERIFIED void reader_lifecycle(CR_ALLOCATOR struct Allocator *a,
                                  CR_ALLOCATOR struct Allocator *buffers) {
    CR_OWN struct Reader *reader = new_reader(a);
    if (!reader) return;
    CR_OWN struct Buffer *buffer = new_buffer(buffers);
    if (!buffer) {
        free_reader(a, CR_MOVE(reader));
        return;
    }
    reader->data = CR_MOVE(buffer);
    free_buffer(buffers, CR_MOVE(reader->data));
    free_reader(a, CR_MOVE(reader));
}
