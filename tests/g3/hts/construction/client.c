#include "kstring.h"

/* Closed entry: the caller supplies neither a record nor a preinitialized buffer. */
int run_constructed(void)
{
    kstring_t *owner = malloc(sizeof(*owner));
    if (!owner) return 1;
    ks_initialize(owner);
    if (kputc('a', owner) == EOF) {
        ks_free(owner);
        free(owner);
        return 2;
    }
    const char *before = ks_str(owner);
    int valid = (*before == 'a');
    int status = ks_resize(owner, 32);
    if (status < 0) {
        valid = valid && (*before == 'a');
    } else {
        const char *fresh = ks_str(owner);
        valid = valid && (*fresh == 'a');
    }
    ks_free(owner);
    free(owner);
    if (!valid) return 4;
    return status < 0 ? 3 : 0;
}
