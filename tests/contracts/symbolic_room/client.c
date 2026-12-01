#include <stddef.h>

struct collection;
struct collection *make_collection(size_t);
int keep_collection(struct collection *, size_t);
void drop_collection(struct collection *);

void use_collection(size_t capacity)
{
    struct collection *owner = make_collection(capacity);
    if (!owner) return;
    keep_collection(owner, capacity);
    drop_collection(owner);
}
