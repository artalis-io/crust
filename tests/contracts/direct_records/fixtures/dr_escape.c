#include "direct.h"

DirectBuf *dr_saved;

/* The direct receiver stored (its address escapes). Synthetic. */
int dr_escape(DirectBuf *br)
{
    dr_saved = br;
    return 0;
}
