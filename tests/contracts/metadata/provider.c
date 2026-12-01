#include <stddef.h>

void *allocate_bytes(size_t);
void *resize_bytes(void *, size_t);
void release_bytes(void *);

struct packet {
    size_t capacity;
    size_t length;
    unsigned char *data;
};

struct packet *packet_new(void)
{
    struct packet *p = allocate_bytes(sizeof(*p));
    if (!p) return 0;
    p->data = 0;
    p->capacity = 2;
    unsigned char *first = resize_bytes(p->data, p->capacity);
    if (!first) {
        release_bytes(p);
        return 0;
    }
    p->data = first;
    p->length = 0;
    p->data[p->length++] = 65;
    p->data[p->length] = 0;
    p->capacity = 4;
    unsigned char *grown = resize_bytes(p->data, p->capacity);
    if (!grown) {
        release_bytes(p->data);
        release_bytes(p);
        return 0;
    }
    p->data = grown;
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
