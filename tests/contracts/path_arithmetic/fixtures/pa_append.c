#include "limited.h"

/* buf_on_data lines 11-15 (Keel 10fad338), transcribed; not production evidence. In the unlimited mode (max_size == 0)
   nothing bounds `b->len + len`. */
int pa_append(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (b->max_size > 0 && len > b->max_size - b->len)
        return -1;
    if (len > b->cap - b->len) {
        size_t need = b->len + len;
        return 1;
    }
    return 0;
}
