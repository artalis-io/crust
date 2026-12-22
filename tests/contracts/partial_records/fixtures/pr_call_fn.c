#include "partial.h"

/* An invocation through an unmodeled function-pointer member. Synthetic. */
int pr_call_fn(PartBuf *br)
{
    br->notify(br->data);
    return 0;
}
