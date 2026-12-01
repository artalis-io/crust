#include "record.h"

int use_record(size_t capacity, size_t offset, size_t length, size_t replacement)
{
    struct record *r = record_new(capacity);
    if (!r)
        return -1;
    unsigned char old_byte;
    {
        const unsigned char *v = record_view(r, offset, length);
        if (!v) {
            record_drop(r);
            return -2;
        }
        old_byte = v[length - 1];
    }
    int status = record_append(r, replacement, 41);
    size_t last = status == 0 ? 2 : 1;
    int result;
    {
        const unsigned char *fresh = record_view(r, last, 1);
        result = fresh ? old_byte + fresh[0] : -3;
    }
    record_drop(r);
    return result;
}
