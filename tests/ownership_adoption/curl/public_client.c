#include "profile.h"
#include "curl_setup.h"
#include "dynbuf.h"

void consume(struct dynbuf *owner)
{
    char *before = Curl_dyn_ptr(owner);
    (void)*before;
    /* The pointer spelling has no further evaluations after this point. */
    CURLcode outcome = Curl_dyn_addn(owner, "0123456789", 10);
    if (outcome == CURLE_OK) {
        char *fresh = Curl_dyn_ptr(owner);
        (void)*fresh;
    }
    Curl_dyn_free(owner);
    free(owner);
}
