#include "kstring.h"

/* Entry owns a heap-allocated string record and its initialized byte buffer. */
void consume_string(kstring_t *owner)
{
    char *before = ks_str(owner);
    (void)*before;
    int status = ks_resize(owner, 32);
    if (status < 0) {
        (void)*before;
        int retry = ks_resize(owner, 64);
        if (retry < 0) {
            (void)*before;
        } else {
            char *again = ks_str(owner);
            (void)*again;
        }
    } else {
        char *after = ks_str(owner);
        (void)*after;
    }
    ks_free(owner);
    free(owner);
}
