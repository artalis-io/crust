#include "record.h"
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

static unsigned failure, attempts, live;

void *allocate_bytes(size_t n)
{
    if (++attempts == failure)
        return NULL;
    void *result = malloc(n);
    if (result)
        ++live;
    return result;
}

void *resize_bytes(void *ptr, size_t n)
{
    assert(ptr && live == 2 && n != 0);
    if (++attempts == failure)
        return NULL;
    return realloc(ptr, n);
}

void release_bytes(void *ptr)
{
    assert(ptr && live > 0);
    free(ptr);
    --live;
}

static void trial(size_t capacity, size_t start, size_t length, size_t replacement,
                  unsigned failed_call, int expected, unsigned expected_attempts)
{
    assert(live == 0);
    attempts = 0;
    failure = failed_call;
    assert(use_record(capacity, start, length, replacement) == expected);
    assert(live == 0 && attempts == expected_attempts);
}

int main(void)
{
    trial(1, 0, 1, 12, 0, -1, 0);
    trial(2, 0, 1, 12, 1, -1, 1);
    trial(2, 0, 1, 12, 2, -1, 2);
    trial(2, 0, 0, 12, 0, -2, 2);
    trial(2, SIZE_MAX, 1, 12, 0, -2, 2);
    trial(7, 1, SIZE_MAX, 12, 0, -2, 2);
    trial(2, 0, 1, 2, 0, 46, 2);
    trial(2, 0, 2, 12, 3, 58, 3);
    trial(2, 1, 1, 12, 0, 70, 3);
    trial(129, 0, 1, 3, 0, 58, 3);
    return 0;
}
