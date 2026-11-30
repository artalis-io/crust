#ifndef CRUST_H
#define CRUST_H
#ifdef CRUST_ANALYSIS
#define CR_DETAIL(s) __attribute__((annotate("crust." s)))
#else
#define CR_DETAIL(s)
#endif
#define CR_RETURN_INTERFACE CR_DETAIL("return.interface")
#define CR_VERIFIED CR_DETAIL("verified")
#define CR_ALLOCATOR CR_DETAIL("allocator")
#define CR_TRUST_ALLOC_TRY_CREATE CR_DETAIL("trust.alloc.try_create")
#define CR_TRUST_ALLOC_DESTROY CR_DETAIL("trust.alloc.destroy")
#define CR_DEEP_CALLBACK CR_DETAIL("callback.deep_destroy")
#define CR_TRUST_ALLOC_DEEP_DESTROY CR_DETAIL("trust.alloc.deep_destroy")
#define CR_INTERFACE CR_DETAIL("interface")
#define CR_OWN CR_DETAIL("own")
#define CR_ARENA CR_DETAIL("arena")
#define CR_CHILD CR_DETAIL("child")
#define CR_TRUST_ARENA_CREATE CR_DETAIL("trust.arena.create")
#define CR_TRUST_ARENA_ALLOC CR_DETAIL("trust.arena.alloc")
#define CR_TRUST_ARENA_RESET CR_DETAIL("trust.arena.reset")
#define CR_TRUST_ARENA_DESTROY CR_DETAIL("trust.arena.destroy")
#define CR_BORROW CR_DETAIL("borrow")
#define CR_MUT CR_DETAIL("mut")
#define CR_END(x) ((void)(x))
#define CR_TRUST_RETURN_SHARED CR_DETAIL("trust.return.shared")
#define CR_TRUST_RETURN_MUT CR_DETAIL("trust.return.mut")
#define CR_TRUST_TRY_CREATE CR_DETAIL("trust.try.create")
#define CR_TRUST_CREATE CR_DETAIL("trust.create")
#define CR_TRUST_DESTROY CR_DETAIL("trust.destroy")
#define CR_TRUST_INSPECT CR_DETAIL("trust.inspect")
#define CR_TRUST_MUTATE CR_DETAIL("trust.mutate")
#define CR_MOVE(x) _Generic((x), default: (x))
#endif
