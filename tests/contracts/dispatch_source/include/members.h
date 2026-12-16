#ifndef DS_MEMBERS_H
#define DS_MEMBERS_H
#include "limited.h"

/* E2: a connection embedding its request (the shape of Keel ee63966's KlHttpConn -> req.body_reader), with
   integer members written during a dispatch, and variants that E2 refuses: a union member, a bit-field and a
   packed record. Synthetic. */
typedef struct { struct vbase *reader; size_t seen; } Req;
typedef struct { int cut; int status; Req req; unsigned flag : 1; long tail; } Conn;
typedef struct { union { int cut; long wide; } u; Req req; } UConn;
typedef struct __attribute__((packed)) { int cut; Req req; } PConn;

/* S2: a connection whose state is read in unmodelled conditions, with imported read-only queries (declared only:
   their contracts are premised, not verified) and one function that is not read-only. Synthetic. */
typedef enum { ST_READING, ST_SUSPENDED, ST_CLOSED } St;
typedef struct { int cut; int paused; St state; Req req; volatile int vol; } SConn;
int sconn_resumed(const SConn *c);
int sconn_other(const SConn *c);
void sconn_touch(SConn *c);

/* M1: a connection for nested direct calls (f -> h -> g -> the reader's feed): integer members written at two
   levels, one read, an imported read-only query. Synthetic. */
typedef struct { int cut; int owed; int paused; Req req; } NConn;
int nconn_resumed(const NConn *c);
#endif
