#include "record.h"

void acquire_and_drop(size_t capacity)
{
    struct record *r = record_new(capacity);
    if (!r)
        return;
    record_drop(r);
}
