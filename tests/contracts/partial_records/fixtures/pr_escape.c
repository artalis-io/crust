#include "partial.h"

PrMode *pr_saved;

/* The address of an unmodeled member escapes. Synthetic. */
int pr_escape(PartBuf *br)
{
    pr_saved = &br->mode;
    return 0;
}
