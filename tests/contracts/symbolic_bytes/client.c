#include <stddef.h>

struct collection;
struct collection *make_collection(size_t,size_t);
int keep_collection(struct collection *, size_t);
void drop_collection(struct collection *);

void use_collection(size_t capacity,size_t index)
{
    struct collection *owner = make_collection(capacity,index);
    if (!owner) return;
    keep_collection(owner, capacity);
    drop_collection(owner);
}
