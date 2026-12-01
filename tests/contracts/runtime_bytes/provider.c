#include "record.h"

void *allocate_bytes(size_t size);
void *resize_bytes(void *, size_t size);
void release_bytes(void *);

struct record {
    size_t capacity;
    size_t length;
    unsigned char *data;
};

struct record *record_new(size_t capacity)
{
    if (capacity < 2)
        return NULL;
    struct record *r = allocate_bytes(sizeof(*r));
    if (!r)
        return NULL;
    r->data = allocate_bytes(capacity);
    if (!r->data) {
        release_bytes(r);
        return NULL;
    }
    r->capacity = capacity;
    r->data[0] = 17;
    r->data[1] = 29;
    r->length = 2;
    return r;
}

int record_append(struct record *r, size_t new_capacity, unsigned char value)
{
    if (new_capacity <= r->length)
        return -1;
    unsigned char *fresh = resize_bytes(r->data, new_capacity);
    if (!fresh)
        return -1;
    r->data = fresh;
    r->capacity = new_capacity;
    r->data[r->length++] = value;
    return 0;
}

const unsigned char *record_view(struct record *r, size_t offset, size_t length)
{
    if (length == 0 || offset > r->length || length > r->length - offset)
        return NULL;
    return r->data + offset;
}

void record_drop(struct record *r)
{
    release_bytes(r->data);
    release_bytes(r);
}
