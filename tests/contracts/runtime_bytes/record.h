#ifndef RUNTIME_BYTES_RECORD_H
#define RUNTIME_BYTES_RECORD_H

#include <stddef.h>

struct record;
struct record *record_new(size_t capacity);
int record_append(struct record *, size_t new_capacity, unsigned char value);
const unsigned char *record_view(struct record *, size_t offset, size_t length);
void record_drop(struct record *);

int use_record(size_t capacity, size_t offset, size_t length, size_t replacement);

#endif
