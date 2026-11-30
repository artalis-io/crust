# Sealed package and ordered consumption

At the C boundary a package is a ghost ownership predicate. A factory's successful
return establishes a fresh resource tree, an interface ABI and an installed
destructor for that tree. Its private witness lists live allocation bases, their
allocator capabilities and byte extents. The value that witnesses an extent is
captured at allocation. Equality of source spellings across assignments provides
insufficient evidence for extent equality. The producer analysis evaluates immutable
symbolic values or concrete target sizes and supplies canonical tokens. The tree
uses postorder, ending in its enclosing allocation. This version requires a single
specified release order, including among siblings. Some safe alternate orders are
therefore rejected.

For each possible success state the verifier checks that the installed public
member and enclosing layout match the recovered layout in the destructor. It
compares the expected discharge obligations with release events obtained by
evaluating the destructor on that state. Each compared event carries allocation
base identity, allocator identity and size. A match also requires the count and
order to agree. Missing releases, an interior address, a sibling's allocator or
a stale capacity value fail these checks. The witness contains no runtime metadata.
Sound lowering requires the bases to denote fresh, disjoint, live objects, valid
alignment and stable allocator instances throughout. The current producer profile
seals fully initialized objects at exclusive ownership, with no lexical, external
or region loans. Unknown aliases or callable capabilities require additional
obligations before admitting a broader client.

The linker checks all normal factory paths and the relevant destructor for each
successful path before making the public contract available. A nullable result
separates the null branch with no obligations from the successful branch with one
opaque owning permission. A client may move that permission into a fresh place,
create shared loans, end them and consume the owner exactly once through the
registered public slot. Movement or consumption while borrowed fails. Normal
exit requires discharge of every successful acquisition. An abstract client is
parametric in the concrete factory witness. Distinct concrete implementations may
produce the same public interface after passing their own body and ABI checks.
The public contract requires each linked allocator to stay live through release.
Client operations exclude mutating the callback slot and any escaping alias.

The C++ library checks independently supplied implementation evidence and offers
an abstract client machine. The production source adapter lowers C client paths in Python. The C++ executable
replays the linked factory witnesses and each lowered client path, compares every
post-state, checks null and nonnull branch observations and requires complete
discharge at every return. This finite translation check still depends on accurate
source lowering and path coverage. The package_trace differential driver compares actual
C++ prefix transitions against the Lean client model. Its owner components track
per-place possession. The single loan observed in those fixtures names its owner
place. Fresh identities are quotiented by renaming, since the restricted abstract
client cannot compare owners for address equality. The library itself accepts
multiple shared loans.

crust-package-check consumes one bounded text witness from stdin. The first three
records are layout, installed and recovered, each with the interface type,
enclosing type, projection member and destructor identifier. Next come owns
records in discharge order, then release events. Each carries three
whitespace-free tokens for base, allocator and byte extent. Exit codes are zero
for matching evidence, one for a failed obligation and two for malformed input.
A successful run on manually generated input attests only to the supplied
witness. The production driver obtains both the expected witness and the observed
events by checking the selected C bodies.

In --client mode the checker first reads factory NAME / evidence / end_factory
groups. It then reads client INTERFACE OWNER_COUNT LOAN_COUNT and one or more
path / operations / return groups, ending in complete. Each instruction carries
an explicit expected post-state. L denotes a live owner, N a known null, and -
an empty or consumed place. The slash separates owner places from the list of
loan origins. These are canonical slot indices. A successful comparison demands
matching post-states after every instruction. The C++ entry point receives all
producer traces from the same frozen analysis run. Byte and path bounds reject
oversized evidence.
