#ifndef TI_RECORDS_H
#define TI_RECORDS_H

/* int, 4 bytes of interior padding on LP64, long, two data pointers. */
struct node {
    int id;
    long weight;
    const char *label;
    struct node *next;
};

/* Two same-typed members. */
struct twin {
    int first;
    int second;
    void *spare;
};

struct counter {
    unsigned int flags;
    int count;
    char *name;
};

static const char node_label[] = "node";
#endif
