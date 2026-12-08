/* Synthetic library: a public allocation alignment taken from a generated
 * configuration header (the shape of Keel's KL_ALLOC_ALIGNMENT). Not evidence. */
#ifndef LIB_ALLOCATOR_H
#define LIB_ALLOCATOR_H
#include <lib/alloc_config.h>
#ifdef LIB_ALLOC_ALIGNMENT_CONFIGURED
#define LIB_ALLOC_ALIGNMENT LIB_ALLOC_ALIGNMENT_CONFIGURED
#endif
#endif
