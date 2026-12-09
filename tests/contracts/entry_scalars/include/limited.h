#ifndef ES_LIMITED_H
#define ES_LIMITED_H
#include "containers.h"

/* A container with three size_t members after its owned child (the shape of a bounded buffer). */
typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
    unsigned int small;
    long signed_len;
} LimitBuf;
#endif
