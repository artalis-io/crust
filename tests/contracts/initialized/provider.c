#include <stddef.h>
void *allocate_bytes(size_t);
void release_bytes(void *);
struct packet {
    size_t capacity;
    unsigned char *data;
};
struct packet *packet_new(void)
{
    struct packet *p = allocate_bytes(sizeof(struct packet));
    if (!p) return 0;
    p->capacity = 4;
    p->data = allocate_bytes(p->capacity);
    if (!p->data) {
        release_bytes(p);
        return 0;
    }
    p->data[0] = 65;
    p->data[1] = 0;
    return p;
}
const unsigned char *packet_bytes(struct packet *p)
{
    return p->data;
}
void packet_drop(struct packet *p)
{
    release_bytes(p->data);
    release_bytes(p);
}
