#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);

/* int, 4 bytes of interior padding on LP64, long, then two data pointers. */
struct entry {
    int count;
    long total;
    const char *name;
    struct entry *next;
};

/* Two members of the same type at different offsets. */
struct twin {
    int first;
    int second;
    char *tag;
};

struct flags {
    unsigned int mask;
    int value;
};

static const char entry_label[] = "entry";
