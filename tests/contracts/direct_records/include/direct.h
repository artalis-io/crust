#ifndef DR_DIRECT_H
#define DR_DIRECT_H
#include <stddef.h>
#include "pool.h"

/* DC1/DC2: a record passed directly (no embedded interface first member). Synthetic. */
typedef struct {
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
    char *aux;   /* a pointer member that is not the owned child (for the misidentified-child control) */
} DirectBuf;

/* Another record of a different type (for the designation controls). */
typedef struct {
    PoolAllocator *alloc;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
    char *aux;
} OtherBuf;

/* A record embedding a DirectBuf (the embedded-storage qualification case). */
typedef struct {
    int tag;
    DirectBuf inner;
} Holder;
#endif
