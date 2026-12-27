#pragma once
#include <array>
#include <istream>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <variant>
#include <vector>

namespace crust {
bool checkLoanGraph(const std::string& wire);
bool checkGrowthGraph(const std::string& wire);
enum class Kind { Owner, Loan, Region, Child, Allocator, Symbol, Extent, View, Facts };
struct Slot { std::string name; Kind kind; };
// A projection names a record in the function's bound declaration environment.
struct IntProjection {
    unsigned record, member, bits;
    std::uint64_t bitOffset;
    std::string type = "int";
    bool operator==(const IntProjection& other) const {
        return record == other.record && member == other.member && bits == other.bits && bitOffset == other.bitOffset && type == other.type;
    }
};
struct DefinitionSite { unsigned block, instruction; };
enum class FormalUse { Int, Place, Shared, NullableShared, Exclusive };
struct FormalArgument {
    FormalUse use;
    unsigned slot = 0;
};
using CallArgument = std::variant<DefinitionSite,unsigned>;
// Declaration-bound allocator instances (AllocatorCopy, AllocatorRequire,
// AllocatorInvalidate, ReleaseSized): a descriptor slot designates an instance;
// copy transports the designation, invalidate removes it.
enum class Op { Alloc, Move, Destroy, Shared, Exclusive, End, Read, Write, RegionAlloc, Reset, DestroyWith, Export, ExportWith, ExportNull, ExportAggregate, ExtentSet, ViewBind, ViewPark, ViewResume, InitBytes, ScalarEval, ScalarStore, ScalarLoad, SetNull, ScalarByteRead, ScalarByteWrite, ScalarSlice, ScalarSliceRead, ReadField, DestroySizedValue, DefineInt, StoreMember, LoadMember, StoreRoot, LoadRoot, CallLocal, ArgumentInt, NotEqualInt,
        AllocatorCopy, AllocatorRequire, AllocatorInvalidate, ReleaseSized, StorePointer, TestPointer,
        StoreDescriptor, LoadDescriptor,
        ValueInput, ValueSet, StoreValue, StoreFunction, ExportRecord, LoadValue, ValueArith, ValueScale, CopyBytes };
// CopyBytes (M5): memcpy(child + off, source, n): `a` the owned child, `b` the end local (the checked
// off + n), `arith` the offset and length locals, `literal` the byte-source formal's ordinal.
// ValueScale (M2d): `a * k` (checked) or `a / k` (exact quotient), `k` a positive constant; `a` is
// the result local, `b` the fresh result symbol, `arith` the operand and (false, k), `mul` which.
// ValueArith (M2c): a record provider's checked unsigned addition or subtraction; `a` is the
// result local, `b` the fresh result symbol, `arith` the operands and whether it adds.
// LoadValue (M2b): a record provider's read of a symbolic scalar member into a scalar
// local (an extent slot). Like a descriptor load, it names the symbol it claims the
// member holds (`literal`), and the claim is checked against the member's cell.
// The last five operations belong to exported-record construction (the factory
// route): scalar locals and inputs, member stores of a value or a function
// designator, and the record export.
// StorePointer/TestPointer: typed data-pointer members of the configured record.
// Store a null or non-null representation constant; evaluate `member != NULL` as an int.
// StoreDescriptor/LoadDescriptor: descriptor members reference descriptor storage (an
// allocator slot, operand b); a load claims the referenced storage and is checked.
struct OwnedFieldDestination {
    unsigned receiver, record, member;
};
struct RootScalarPlace {
    OwnedFieldDestination field;
    unsigned bits, alignment;
};
struct Instruction {
    Op op;
    unsigned a; // operand, or source for binary operations
    unsigned b = 0; // destination
    unsigned line = 0;
    unsigned endTerm = 0; // exclusive end for a byte access or offset for a symbolic slice
    unsigned indexTerm = 0; // view-relative size_t index
    unsigned lengthTerm = 0; // captured size_t length for a symbolic slice
    std::optional<std::int64_t> literal = {}; // Executed signed int definition.
    std::optional<DefinitionSite> value = {}; // Executed operand for sized release.
    std::optional<DefinitionSite> offset = {}; // Executed byte offset of a released pointer from its base.
    std::optional<IntProjection> projection = {};
    std::optional<std::array<DefinitionSite,2>> operands = {};
    std::optional<RootScalarPlace> rootScalar = {};
    std::vector<CallArgument> arguments = {}; // Evaluated scalar sites or resource places in prototype order.
    std::optional<std::pair<std::pair<bool,std::uint64_t>,std::pair<bool,std::uint64_t>>> arith = {}; // (slot?, value) x2
    bool add = false;
    bool mul = false;  // ValueScale: multiplication, else division
};
// ResizeChild (M3): an exclusive borrowed receiver's owned child resized through its allocator instance:
// `slot` the child, `destination` the temporary, `allocator`, `extent` the old extent local, `request` the new.
enum class Guard { None, TryAlloc, Present, TryAllocWith, Replace, TryAllocSized, Resize, Query, Compare, ResizeChild, Dispatch };
// Dispatch (L3b): an indirect call `recv->slot(recv, args…)` through the receiver's own interface, applying the
// provider's contract summary. `args` the provider's formals after the receiver (a byte source by the caller's
// byte-source ordinal, a size by a scalar local); `current` the symbols the provider's scalar members hold here;
// `fresh` one unused symbol per scalar member; `test` the int result's comparison with a literal.
struct DispatchCall {
    unsigned slot = 0, recv = 0, provider = 0;
    std::vector<unsigned> args, current, fresh;
    std::vector<char> argKinds;  // 's' a byte-source formal's ordinal, 'v' a scalar local (for correspondence)
    std::optional<std::pair<std::string, std::int64_t>> test = {};
    bool direct = false;  // M1: a direct call (`call`), resolved by directTargets rather than an interface slot
    bool nullable = false;  // M1.2: a nullable direct call (`call_nullable`), resolved to nullableTargets
};
// An operand of a target-width unsigned comparison: a value slot or a constant.
struct CompareOperand {
    bool slot = false;
    std::uint64_t value = 0;
    bool operator==(const CompareOperand& o) const { return slot == o.slot && value == o.value; }
};
struct CompareBranch {
    std::string op; // gt ge lt le eq ne
    CompareOperand left, right;
};
enum class ResizeFailure { Preserve, Consume };
struct ScalarBranch {
    std::string comparison;
    unsigned left, right, yes, no;
    std::string mask;
};
struct ScalarTerm {
    std::string type, operation;
    std::vector<std::string> operands;
};
struct ScalarGraph {
    std::array<unsigned, 5> widths{};
    std::string sizeType;
    unsigned pointerBytes = 0;
    std::vector<ScalarTerm> terms;
    std::map<unsigned, unsigned> fields, extentTerms;
    // Child place -> (metadata declaration ordinal, bytes per element).
    std::map<unsigned, std::pair<unsigned, unsigned>> resultCounts;
    std::map<unsigned, std::pair<std::string, std::string>> resultValues;
    // (owned child, scalar field ordinal) -> required remaining byte extent at export.
    std::map<std::pair<unsigned, unsigned>, unsigned> resultRooms;
    std::map<unsigned, unsigned> resultInitialized;
};
struct Block {
    std::vector<Instruction> instructions;
    std::vector<unsigned> successors; // empty = normal return
    Guard guard = Guard::None;
    unsigned slot = 0;
    unsigned line = 0;
    unsigned allocator = 0; // family operand
    unsigned destination = 0;
    unsigned extent = 0;
    unsigned request = 0; // ResizeChild: the requested extent local
    std::optional<unsigned> byteTerm = {};
    std::optional<ScalarBranch> scalarBranch = {};
    std::variant<std::monostate, std::int64_t, DefinitionSite> scalarReturn = {};
    bool unreachable = false;
    std::optional<DefinitionSite> valueCondition = {};
    bool positiveRequest = false; // Typed nullable creation primitive precondition.
    ResizeFailure resizeFailure = ResizeFailure::Preserve;
    std::optional<OwnedFieldDestination> allocationField = {};
    std::optional<CompareBranch> compare = {};
    std::optional<DispatchCall> dispatch = {};
};
enum class PackageMode { Construct, Mutate, Consume };
struct ExtentRelation {
    unsigned field;
    unsigned metadata;
    unsigned symbol;
};
struct AggregateResult {
    unsigned root = 0;
    std::optional<unsigned> allocator;
    std::vector<unsigned> fields;
    std::optional<PackageMode> mode = PackageMode::Construct;
    std::vector<ExtentRelation> extents = {};
};
struct PrefixResult {
    unsigned owner;
    unsigned symbol;
    std::uint64_t bytes;
};
struct InitializedThrough {
    unsigned owner;
    unsigned metadata;
};
struct ResizeSize {
    unsigned block;
    unsigned metadata;
};
struct ViewIndex {
    unsigned view;
    unsigned metadata;
};
struct MetadataResult {
    unsigned slot;
    unsigned symbol;
};
struct ExtentLiteral {
    unsigned symbol;
    std::uint64_t bytes;
};
struct ViewRange {
    unsigned view;
    std::uint64_t offset;
    std::uint64_t length;
    bool exclusive;
};
struct FirstMember {
    std::string origin;
    std::string member;
    std::string interfaceType;
};
struct NullableSharedInput {
    unsigned parameter, slot;
    IntProjection resultField;
    std::int64_t onNull;
};
struct RecordMember {
    std::string type; // int, uint, long, ulong, llong, ullong, ptr, desc, own (an owned child field) or fn (a function designator)
    unsigned bits, offset, alignment; // offset and alignment in eight-bit bytes
};
// A configured flat record. `integer_record` (typed == false) is the legacy
// spelling of a record whose members are all the signature's int type.
struct IntegerRecordLayout {
    unsigned record, bytes, alignment, intAlignment = 0;
    std::vector<unsigned> offsets; // Declaration order, in eight-bit bytes (legacy form).
    bool typed = false;
    unsigned pointerBits = 0;
    std::vector<RecordMember> members; // Declaration order; filled for both forms.
};
struct ChildFormal {
    unsigned receiverOrdinal, record, member, operandSlot, allocatorSlot;
};
struct LocalSignature {
    std::vector<FormalArgument> parameters;
    bool returnsVoid = false;
    std::optional<ChildFormal> consumedChild = {};
};
// Entry premises of a consumed-record provider. `key` is the symbol of the
// record's captured extent; `alignment` is the premised base alignment.
struct EntryChild {
    unsigned slot, cap; // owned child slot; member ordinal of its extent member
    bool nullable;      // both a null and a live child are explored
};
// A borrowed receiver: the caller keeps ownership and lends the record for the call.
// Shared admits reads only; exclusive admits the record operations of the consumed
// route. Every return must give the record back in its entry lifetime, with the
// entry invariant re-established (and, for shared, every cell unchanged).
enum class ReceiverMode { Shared, Exclusive };
// Symbolic scalar entry values (M2b): the member holds an immutable entry symbol, a
// symbol slot spanning the member's type range. Relations are trusted entry premises
// about the symbols (never about the members): `a <= b`, or `ifPositive > 0 => a <= b`.
struct EntryScalar { unsigned member, symbol; };
struct EntryRelation { unsigned a, b; std::optional<unsigned> ifPositive; };
struct EntryRecord {
    unsigned root, instance, key, alignment;
    std::vector<EntryScalar> scalars = {};
    std::vector<EntryRelation> relations = {};
    std::optional<std::pair<unsigned,unsigned>> descriptor = {}; // member ordinal, referenced storage
    std::optional<EntryChild> child = {};
    // M4: relations declared as exit obligations (opt-in), over the members' current values; the
    // scalar member bounding the child's initialized prefix; whether the resize interface preserves
    // the initialized prefix (R5).
    std::vector<EntryRelation> exitRelations = {};
    std::optional<unsigned> initialized = {};
    bool prefixPreserved = false;
};
// The successful exit of an exported-record construction: the premises a
// consumed-record provider takes at entry (descriptor member, owned child and
// its extent member), checked at the export.
struct ExitRecord {
    unsigned root, instance, key, alignment;
    std::optional<std::pair<unsigned,unsigned>> descriptor = {}; // member ordinal, referenced storage
    std::optional<std::pair<unsigned,unsigned>> child = {};      // owned child slot, extent member ordinal
};
struct Program {
    std::vector<Slot> slots;
    std::vector<Block> blocks;
    std::map<unsigned,LocalSignature> localEntries = {}; // Entry block -> formal resource slots.
    // Nonempty together for an owning interface result. Spelling is scoped to one TU.
    std::string interfaceLayout = {};
    std::string interfaceMember = {};
    std::string interfaceType = {};
    std::optional<AggregateResult> aggregate = {};
    unsigned sizeBits = 0;
    std::vector<ExtentLiteral> literals = {};
    std::vector<ViewRange> ranges = {};
    std::optional<FirstMember> firstMember = {};
    std::vector<PrefixResult> prefixes = {};
    std::optional<ScalarGraph> scalars = {};
    std::vector<MetadataResult> metadataResults = {};
    std::vector<ViewIndex> indices = {};
    std::vector<ResizeSize> resizeSizes = {};
    std::vector<InitializedThrough> initializedThrough = {};
    std::optional<NullableSharedInput> sharedInput = {};
    unsigned scalarSignatureBits = 0;
    std::optional<IntegerRecordLayout> integerRecord = {};
    std::map<unsigned,unsigned> allocatorAlignments = {}; // Scalar-only entry signature, exclusive with sharedInput.
    // Descriptor slots whose allocator instance is supplied by a declared entry premise.
    // When present, every other allocator slot starts without an established instance.
    std::set<unsigned> allocatorInstances = {};
    // Owned record fields (D3c): child owner slot -> (record, member) of an `own` member.
    std::map<unsigned,std::pair<unsigned,unsigned>> ownedFields = {};
    // A void provider (`scalar_function void BITS`): no scalar result is returned.
    bool voidResult = false;
    // Consumed-record provider entry: the premised entry inventory of a provider
    // that receives ownership of one live typed record (entry contract E1-E7).
    std::optional<EntryRecord> entryRecord = {};
    bool borrowShape = false;                       // `aggregate_borrow`: the receiver is lent, not consumed
    std::optional<ReceiverMode> receiver = {};      // declared with `receiver shared|exclusive`
    // L3d (`entry_root_nullable`): a borrowed caller's entry root is nullable; the null alternative (the root
    // null, nothing else premised) is checked separately, every return leaving nothing live.
    bool entryRootNullable = false;
    // Further provider formals after the receiver (M2a), in signature order: ordinal and kind
    // (`size` or `byte_source`). Declared only: no slot, value or region is bound to them.
    std::vector<std::pair<unsigned,std::string>> providerInputs = {};
    // Path arithmetic (M2c): the facts slot, and each `size` formal's (ordinal, local, symbol).
    std::optional<unsigned> factsSlot = {};
    std::vector<std::array<unsigned,3>> inputValues = {};
    // M5: trusted caller premises of byte-source formals (ordinals): a readable, initialized region valid
    // throughout the invocation of at least the value of a declared `size` formal (source -> length
    // ordinal); no overlap with the receiver's record or owned child; no interfering writes.
    std::map<unsigned,unsigned> sourceRegions = {};
    std::set<unsigned> sourceDisjoint = {}, sourceUnshared = {};
    // L3a: the configured byte range (offset, size) of the record's function-pointer table, and the
    // receiver's interface at entry (an entry premise): each slot's byte offset and its designator.
    std::optional<std::pair<unsigned,unsigned>> interfaceTable = {};
    std::optional<std::vector<std::pair<unsigned,unsigned>>> entryInterface = {};
    // L3b: provider summaries by provider id, each derived from an embedded verified provider graph (whose
    // text is kept for serialization).
    std::map<unsigned, struct DispatchSummary> dispatchTargets = {};
    std::set<unsigned> directTargets = {};  // M1: the dispatchTargets ids a `call` may resolve to
    // M1.2: qualified nullable-entry direct targets (a `call_nullable` resolves to them; never dispatch targets)
    std::map<unsigned, struct NullableSummary> nullableTargets = {};
    std::vector<std::pair<unsigned, std::string>> providerGraphs = {};
    bool pointerResult = false;                       // the function returns a pointer: NULL or an export
    std::map<unsigned,unsigned> tokens = {};          // token symbol slot -> bits of its input conversion
    std::map<unsigned,std::pair<unsigned,unsigned>> ownedExtents = {}; // owned child -> (record, extent member)
    std::optional<ExitRecord> exitRecord = {};
    std::map<std::uint64_t,std::string> designators = {}; // designator id -> static function name
};
// L3b: a verified provider's normal-return outcomes, grouped by returned value and by what happened to the
// receiver's owned child (kept in its lifetime, replaced by a new one, null); members unchanged in a class hold
// their entry symbol at every return of it.
enum class ChildOutcome { Preserve, Replace, Null };
struct OutcomeClass {
    std::optional<std::int64_t> value;
    ChildOutcome child;
    std::vector<unsigned> unchanged;
    bool entryNull = false;  // E1: every return of the class comes from the entry state whose owned child is null
    bool operator<(const OutcomeClass& o) const {
        return std::tie(value, child, unchanged, entryNull) < std::tie(o.value, o.child, o.unchanged, o.entryNull);
    }
};
struct DispatchSummary {
    EntryRecord entry;
    IntegerRecordLayout layout;
    unsigned sizeBits = 0;
    std::optional<std::pair<unsigned,unsigned>> table;
    std::optional<std::vector<std::pair<unsigned,unsigned>>> iface;
    std::optional<ReceiverMode> receiver;
    bool voidResult = false;
    std::vector<std::pair<unsigned,std::string>> inputs;
    std::map<unsigned,unsigned> regions;
    std::set<unsigned> disjoint, unshared;
    std::vector<OutcomeClass> classes;
    bool consumes = false;
    std::map<unsigned,std::pair<unsigned,unsigned>> ownedFields;  // the provider's owned-field projections
};
// L3b: the summary of a provider accepted by its own checker, from its actual return states; nullopt when the
// provider is refused (not accepted, or an outcome outside the summary model).
std::optional<DispatchSummary> summaryOf(const Program& provider);
// M1.2: a nullable-entry provider's contract: its live summary and its null-receiver result values.
struct NullableSummary {
    DispatchSummary live;
    std::vector<std::optional<std::int64_t>> nullValues;
};
std::optional<NullableSummary> nullableSummaryOf(const Program& provider);
struct Result {
    std::string code; // empty = accepted, CR9xx = unsupported
    std::string message;
    unsigned line = 0;
};
Result checkInstructionForms(const Program&);
Result verify(const Program&, std::optional<std::int64_t> expected = {});
// Resource judgment conditional on any supplied scalar pruning claims.
Result verifyOwnership(const Program&);
Result verifyWithWitness(const Program&, std::string& witness);
// Checked provider composition: the consumed-record provider `consumer` is analysed
// from the transport of every successful exit of the exported-record construction
// `producer`. `report` receives one canonical JSON line per distinct exit and a verdict.
Result compose(const Program& producer, const Program& consumer, std::string& report);
// `borrow-exits`: the canonical state at every reached return of a borrowed-receiver
// provider, each with whether the borrowed-return check holds, then a verdict.
Result borrowExits(const Program& p, std::string& report);
// L1 contract closure (`closure-exits`): each return of a factory or a borrowed-receiver
// provider `producer`, with whether each of `consumer`'s entry values premises (E5, E8-E10) holds
// there, then the producer's own verdict and the closure verdict.
Result closure(const Program& producer, const Program& consumer, std::string& report);
std::string dump(const Program&);
// Qualification probe of the native elimination (M2c): see kernel.cpp closeProbe.
std::string closeProbe(std::istream&);
// Qualification probe of the entailment's two attempts: see kernel.cpp entailsProbe.
std::string entailsProbe(std::istream&);
}
