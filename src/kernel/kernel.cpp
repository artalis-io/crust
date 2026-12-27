#include <set>
#include "kernel.hpp"
#include "scalar_cfg.hpp"

#include <algorithm>
#include <deque>
#include <limits>
#include <map>
#include <sstream>
#include <utility>
#include <tuple>

namespace crust {
namespace {
// These predicates consume byte counts. The caller establishes the backing
// allocation, initialized prefix and permissions independently.
bool containsBytes(std::uint64_t capacity, std::uint64_t offset, std::uint64_t length) {
    return offset <= capacity && length <= capacity - offset;
}

bool disjointBytes(const ViewRange& a, const ViewRange& b) {
    if (a.offset <= b.offset) return a.length <= b.offset - a.offset;
    return b.length <= a.offset - b.offset;
}

// Each live identity has exactly one owner. During transfer it takes its
// destination owner's canonical name. Transfer requires all loans released.
using Bindings = std::vector<int>;
using ScalarValues = std::map<std::pair<unsigned,unsigned>,std::int64_t>;
struct SuspendedCall {
    unsigned block, instruction;
    ScalarValues definitions;
    std::map<unsigned,std::int64_t> arguments;
    std::map<unsigned,unsigned> places;
    bool operator<(const SuspendedCall& other) const {
        return std::tie(block,instruction,definitions,arguments,places) <
               std::tie(other.block,other.instruction,other.definitions,other.arguments,other.places);
    }
};
struct AllocationRecord {
    unsigned allocator;
    std::uint64_t extent;
    std::optional<unsigned> alignment;
    std::map<std::optional<unsigned>,std::int64_t> cells;
    // Initialized data-pointer members of this lifetime: true when non-null.
    // A pointer cell is representation evidence only; it confers no authority.
    std::map<unsigned,bool> pointers = {};
    // Initialized descriptor members of this lifetime: the referenced storage slot.
    std::map<unsigned,unsigned> descriptors = {};
    unsigned incarnation = 0;
    // Receiver incarnation, declaration, member. Present only after success.
    std::optional<std::tuple<unsigned,unsigned,unsigned>> installed = {};
    // An entry child whose captured extent is not a known constant: it is only the
    // value of the related member (record incarnation, member ordinal) of its record.
    bool entryExtent = false;
    std::optional<std::pair<unsigned,unsigned>> related = {};
    // A captured extent that is an input token (a symbol slot), not a known constant.
    std::optional<unsigned> token = {};
    // Value members holding a symbol (an extent literal or a token), and
    // function-designator members holding a designator identifier.
    std::map<unsigned,unsigned> symbols = {};
    std::map<unsigned,std::uint64_t> functions = {};
    // Acquisition origin: the size was named through a scalar local. Read only by
    // composition, whose transport keeps the extent evidence of the Lean reference
    // (which records none for such an acquisition); standalone checks never read it.
    bool scalarLocal = false;
    // M4 (Lean prefixBounds): symbols S with at least the first min(S) bytes of this lifetime
    // initialized; and, for a resize's replacement, its captured extent symbol.
    std::optional<std::vector<unsigned>> prefixBounds = {};
    std::optional<unsigned> captured = {};
    bool operator<(const AllocationRecord& other) const {
        return std::tie(allocator,extent,alignment,cells,pointers,descriptors,incarnation,installed,entryExtent,related,token,symbols,functions,scalarLocal,prefixBounds,captured) <
               std::tie(other.allocator,other.extent,other.alignment,other.cells,other.pointers,other.descriptors,
                        other.incarnation,other.installed,other.entryExtent,other.related,other.token,other.symbols,other.functions,
                        other.scalarLocal,other.prefixBounds,other.captured);
    }
};
// M3: a pending replacement of a borrowed receiver's owned child (Lean `PendingReplacement`): the
// receiver incarnation, the child member's slot, the retired child incarnation, the replacement
// incarnation and the allocator instance. Set by a successful child resize; discharged only by
// storing the installed replacement's captured extent into the receiver's extent member.
struct PendingReplacement {
    unsigned receiver, child, retired, replacement, instance;
    bool operator<(const PendingReplacement& o) const {
        return std::tie(receiver,child,retired,replacement,instance) <
               std::tie(o.receiver,o.child,o.retired,o.replacement,o.instance);
    }
};
struct State {
    Bindings bindings;
    // On owners this is allocation extent, on metadata places it is the stored value.
    // Symbols name immutable extent expressions within the admitted invocation.
    std::vector<int> extents;
    // A present prefix belongs to the allocation lifetime, even when it is zero.
    std::vector<std::optional<std::uint64_t>> prefixes;
    ScalarValues definitions = {};
    std::map<unsigned,AllocationRecord> allocations = {};
    unsigned nextIncarnation = 0;
    unsigned cursor = 0;
    std::optional<SuspendedCall> call = {};
    // Allocator descriptor slot -> designated instance. An absent entry means the
    // slot designates its own declared instance; nullopt designates none. This is
    // not an ownership binding and carries no release obligation.
    std::map<unsigned,std::optional<unsigned>> designations = {};
    // Produced input tokens and their current unsigned range on this path.
    std::map<unsigned,std::pair<std::uint64_t,std::uint64_t>> ranges = {};
    // Path facts of a record provider (M2c): rows `c + Σ aᵢ·xᵢ ≤ 0`, column i+1 the symbol in slot i.
    std::vector<std::vector<__int128>> facts = {};
    std::optional<PendingReplacement> pending = {};
    bool operator<(const State& other) const {
        return std::tie(bindings, extents, prefixes, definitions, allocations, nextIncarnation, cursor, call, designations, ranges, facts, pending) <
               std::tie(other.bindings, other.extents, other.prefixes, other.definitions, other.allocations, other.nextIncarnation, other.cursor, other.call, other.designations, other.ranges, other.facts, other.pending);
    }
};
// M3 (Lean `Program.resizesChild`, `pendingAllows`): the program resizes its receiver's child; the
// operations a block may contain while a replacement is pending; an install of a resize's replacement.
bool resizesChild(const Program& p) {
    return std::any_of(p.blocks.begin(), p.blocks.end(), [](const Block& b) {
        return b.guard == Guard::ResizeChild || b.guard == Guard::Dispatch; });
}
bool pendingAllows(Op op) {
    return op == Op::Move || op == Op::StoreValue || op == Op::ValueArith || op == Op::ValueScale ||
           op == Op::ValueSet || op == Op::DefineInt;
}
bool installsReplacement(const Program& p, const Instruction& i) {
    return i.op == Op::Move && p.entryRecord && p.entryRecord->child && i.b == p.entryRecord->child->slot &&
        std::any_of(p.blocks.begin(), p.blocks.end(), [&](const Block& b) {
            return b.guard == Guard::ResizeChild && b.slot == i.b && b.destination == i.a; });
}
std::optional<unsigned> designated(const State& state, unsigned descriptor) {
    const auto found = state.designations.find(descriptor);
    return found == state.designations.end() ? std::optional<unsigned>(descriptor) : found->second;
}
constexpr int unknownExtent = -1;
constexpr int empty = 0;
constexpr int owning = 1;
constexpr int knownNull = -1; // negative loan targets start at -2
bool vacant(int binding) { return binding == empty || binding == knownNull; }
constexpr unsigned maxSlots = 128;
constexpr unsigned maxStates = 8192;

// Owner provenance lies above every loan target and region parent link.
constexpr int firstAllocatorTag = static_cast<int>(2 * maxSlots + 2);
constexpr int firstParkedTag = firstAllocatorTag + static_cast<int>(maxSlots);
int parkedTag(unsigned owner) { return firstParkedTag + static_cast<int>(owner); }
int allocatorTag(unsigned parameter) { return firstAllocatorTag + static_cast<int>(parameter); }

bool binary(Op op) {
    return op == Op::DestroySizedValue || op == Op::ReleaseSized || op == Op::AllocatorCopy || op == Op::AllocatorRequire || op == Op::ScalarLoad || op == Op::ScalarStore || op == Op::ViewBind || op == Op::ExtentSet || op == Op::Move || op == Op::Shared || op == Op::Exclusive || op == Op::RegionAlloc || op == Op::DestroyWith || op == Op::ExportWith;
}
const char* name(Op op) {
    switch (op) {
    case Op::ScalarSliceRead: return "scalar_slice_read";
    case Op::ScalarSlice: return "scalar_slice";
    case Op::ScalarByteWrite: return "scalar_byte_write";
    case Op::ScalarByteRead: return "scalar_byte_read";
    case Op::SetNull: return "set_null";
    case Op::ScalarStore: return "scalar_store";
    case Op::ScalarLoad: return "scalar_load";
    case Op::ScalarEval: return "scalar_eval";
    case Op::InitBytes: return "init_bytes";
    case Op::ViewBind: return "view_bind";
    case Op::ViewPark: return "view_park";
    case Op::ViewResume: return "view_resume";
    case Op::ExtentSet: return "extent_set";
    case Op::Alloc: return "alloc";
    case Op::Move: return "move";
    case Op::Destroy: return "destroy";
    case Op::DestroySizedValue: return "destroy_sized_value";
    case Op::ReleaseSized: return "release_sized";
    case Op::AllocatorCopy: return "allocator_copy";
    case Op::AllocatorInvalidate: return "allocator_invalidate";
    case Op::AllocatorRequire: return "allocator_require";
    case Op::Shared: return "shared";
    case Op::Exclusive: return "exclusive";
    case Op::End: return "end";
    case Op::NotEqualInt: return "not_equal_int";
    case Op::DefineInt: return "define_int";
    case Op::CallLocal: return "call_local";
    case Op::ArgumentInt: return "argument_int";
    case Op::StoreRoot: return "store_root";
    case Op::LoadRoot: return "load_root";
    case Op::StoreMember: return "store_member";
    case Op::LoadMember: return "load_member";
    case Op::StorePointer: return "store_pointer";
    case Op::TestPointer: return "test_pointer";
    case Op::StoreDescriptor: return "store_descriptor";
    case Op::LoadDescriptor: return "load_descriptor";
    case Op::ReadField: return "read_field";
    case Op::Read: return "read";
    case Op::Write: return "write";
    case Op::RegionAlloc: return "region_alloc";
    case Op::Reset: return "reset";
    case Op::DestroyWith: return "destroy_with";
    case Op::Export: return "export";
    case Op::ExportWith: return "export_with";
    case Op::ExportNull: return "export_null";
    case Op::ExportAggregate: return "export_aggregate";
    case Op::ValueInput: return "value_input";
    case Op::ValueSet: return "value_set";
    case Op::StoreValue: return "store_value";
    case Op::LoadValue: return "load_value";
    case Op::ValueArith: return "value_arith";
    case Op::ValueScale: return "value_scale";
    case Op::CopyBytes: return "copy_bytes";
    case Op::StoreFunction: return "store_function";
    case Op::ExportRecord: return "export_record";
    }
    return "invalid";
}
const char* kindName(Kind kind) {
    switch (kind) {
    case Kind::Owner: return "owner";
    case Kind::Loan: return "loan";
    case Kind::Region: return "region";
    case Kind::Child: return "child";
    case Kind::Allocator: return "allocator";
    case Kind::View: return "view";
    case Kind::Facts: return "facts";
    case Kind::Extent: return "extent";
    case Kind::Symbol: return "symbol";
    }
    return "invalid";
}
bool accepts(Op op, Kind a, Kind b) {
    switch (op) {
    case Op::ScalarSliceRead: case Op::ScalarSlice: return a == Kind::Owner && b == Kind::Loan;
    case Op::ScalarByteRead: case Op::ScalarByteWrite: case Op::SetNull: return a == Kind::Owner;
    case Op::Alloc: case Op::Destroy: return a == Kind::Owner || a == Kind::Region;
    case Op::Move: return (a == Kind::Owner || a == Kind::Region) && a == b;
    case Op::Shared: case Op::Exclusive: return (a == Kind::Owner || a == Kind::Child || a == Kind::Loan) && b == Kind::Loan;
    case Op::ViewBind: return a == Kind::Owner && b == Kind::View;
    case Op::InitBytes: case Op::ViewPark: case Op::ViewResume: return a == Kind::View;
    case Op::StoreRoot: case Op::LoadRoot: return a == Kind::Owner;
    case Op::StoreMember: case Op::StorePointer: case Op::StoreDescriptor: return a == Kind::Owner || a == Kind::Loan;
    case Op::LoadMember: case Op::ReadField: case Op::TestPointer: case Op::LoadDescriptor: return a == Kind::Loan;
    case Op::End: return a == Kind::Loan || a == Kind::View;
    case Op::Read: case Op::Write: return a == Kind::Owner || a == Kind::Child || a == Kind::Loan || a == Kind::View;
    case Op::RegionAlloc: return a == Kind::Region && b == Kind::Child;
    case Op::Reset: return a == Kind::Region;
    case Op::DestroySizedValue: case Op::ReleaseSized: case Op::DestroyWith: case Op::ExportWith: return a == Kind::Owner && b == Kind::Allocator;
    case Op::AllocatorCopy: case Op::AllocatorRequire: return a == Kind::Allocator && b == Kind::Allocator;
    case Op::AllocatorInvalidate: return a == Kind::Allocator;
    case Op::Export: case Op::ExportAggregate: return a == Kind::Owner;
    case Op::ExtentSet: return (a == Kind::Extent || a == Kind::Symbol) && b == Kind::Extent;
    case Op::ArgumentInt: case Op::CallLocal: case Op::NotEqualInt: case Op::DefineInt: case Op::ScalarEval: case Op::ScalarStore: case Op::ScalarLoad: case Op::ExportNull: return false; // no slot operands
    case Op::ValueInput: return a == Kind::Extent && b == Kind::Symbol;
    case Op::ValueSet: return a == Kind::Extent && (b == Kind::Symbol || b == Kind::Extent);
    case Op::StoreValue: return a == Kind::Owner && b == Kind::Extent;
    case Op::LoadValue: return a == Kind::Loan && b == Kind::Extent;
    case Op::ValueArith: case Op::ValueScale: return a == Kind::Extent && b == Kind::Symbol;
    case Op::CopyBytes: return a == Kind::Owner && b == Kind::Extent;
    case Op::StoreFunction: case Op::ExportRecord: return a == Kind::Owner;
    }
    return false;
}
bool exports(Op op) {
    return op == Op::ExportAggregate || op == Op::Export || op == Op::ExportWith || op == Op::ExportNull || op == Op::ExportRecord;
}
bool identifier(const std::string& text) {
    auto initial = [](char c) {
        return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
    };
    return !text.empty() && initial(text.front()) &&
           std::all_of(text.begin() + 1, text.end(), [&](char c) {
               return initial(c) || (c >= '0' && c <= '9');
           });
}
void writeProjection(std::ostream& out, const Program& p) {
    if (p.firstMember) {
        const auto& f = *p.firstMember;
        out << "first_member " << f.origin << ' ' << f.member << ' ' << f.interfaceType << " 0\n";
    }
}
Result validate(const Program& p) {
    if (auto result = checkScalarBindings(p); !result.code.empty()) return result;
    if (p.blocks.empty() || p.blocks.size() > 8192 || p.slots.size() > maxSlots)
        return {"CR900", "invalid or oversized program"};
    const bool hasInterface = !p.interfaceLayout.empty() || !p.interfaceMember.empty() || !p.interfaceType.empty();
    if (hasInterface && (!identifier(p.interfaceLayout) || !identifier(p.interfaceMember) ||
                         !identifier(p.interfaceType) || p.interfaceLayout == p.interfaceType))
        return {"CR900", "invalid owning interface layout"};
    if (p.firstMember) {
        const auto& f = *p.firstMember;
        if (!p.aggregate || !identifier(f.origin) || !identifier(f.member) || !identifier(f.interfaceType) ||
            f.origin == f.interfaceType)
            return {"CR900", "invalid first-member package projection"};
    }
    if (p.aggregate) {
        const auto& tree = *p.aggregate;
        auto isKind = [&](unsigned slot, Kind kind) {
            return slot < p.slots.size() && p.slots[slot].kind == kind;
        };
        if (hasInterface || !isKind(tree.root, Kind::Owner) || tree.fields.empty() ||
            (tree.allocator && !isKind(*tree.allocator, Kind::Allocator)))
            return {"CR900", "invalid owned result schema"};
        std::vector<unsigned> unique{tree.root};
        for (auto field : tree.fields) {
            if (!isKind(field, Kind::Owner) || std::find(unique.begin(), unique.end(), field) != unique.end())
                return {"CR900", "invalid or overlapping owned result place"};
            unique.push_back(field);
        }
    }
    auto kind = [&](unsigned slot, Kind expected) {
        return slot < p.slots.size() && p.slots[slot].kind == expected;
    };
    if ((p.sizeBits && p.sizeBits != 32 && p.sizeBits != 64) ||
        ((!p.ranges.empty() || !p.literals.empty()) && !p.sizeBits))
        return {"CR900", "missing or unsupported target size width"};
    const std::uint64_t sizeMax = p.sizeBits == 32 ? std::numeric_limits<std::uint32_t>::max() :
                                                    std::numeric_limits<std::uint64_t>::max();
    std::vector<bool> described(p.slots.size());
    for (const auto& lit : p.literals) {
        if (!kind(lit.symbol, Kind::Symbol) || described[lit.symbol] || lit.bytes > sizeMax)
            return {"CR900", "invalid literal extent symbol"};
        described[lit.symbol] = true;
    }
    for (const auto& range : p.ranges) {
        if (!kind(range.view, Kind::View) || described[range.view] || !range.length ||
            !containsBytes(sizeMax, range.offset, range.length))
            return {"CR900", "invalid or unrepresentable view range"};
        described[range.view] = true;
    }
    for (unsigned n = 0; n < p.slots.size(); ++n)
        if (kind(n, Kind::View) && !described[n]) return {"CR900", "missing view range"};
    auto scalar = [&](unsigned slot) { return kind(slot, Kind::Symbol) || kind(slot, Kind::Extent); };
    std::set<unsigned> sliceLoans;
    for (const auto& block : p.blocks)
        for (const auto& i : block.instructions)
            if (i.op == Op::ScalarSlice) sliceLoans.insert(i.b);
    const bool opened = p.aggregate && p.aggregate->mode && p.aggregate->mode != PackageMode::Construct;
    if (p.aggregate) {
        const auto& g = *p.aggregate;
        std::vector<bool> fields(p.slots.size()), metadata(p.slots.size());
        for (const auto& r : g.extents) {
            const bool establishedByConstructor = std::any_of(p.prefixes.begin(), p.prefixes.end(),
                [&](const PrefixResult& claim) { return claim.owner == r.field && claim.symbol == r.symbol; });
            if ((!opened && !establishedByConstructor) || std::find(g.fields.begin(), g.fields.end(), r.field) == g.fields.end() ||
                !kind(r.metadata, Kind::Extent) || !kind(r.symbol, Kind::Symbol) ||
                fields[r.field] || metadata[r.metadata]) return {"CR900", "invalid extent relation"};
            fields[r.field] = metadata[r.metadata] = true;
        }
    }
    std::vector<bool> metadataClaims(p.slots.size());
    for (const auto& claim : p.metadataResults) {
        if (!p.aggregate || opened || p.scalars || !kind(claim.slot, Kind::Extent) ||
            !kind(claim.symbol, Kind::Symbol) || !described[claim.symbol] || metadataClaims[claim.slot] ||
            std::any_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                        [&](const ExtentRelation& r) { return r.metadata == claim.slot; }))
            return {"CR900", "invalid independent metadata result contract"};
        metadataClaims[claim.slot] = true;
    }
    std::set<std::pair<unsigned, unsigned>> throughClaims;
    for (const auto& claim : p.initializedThrough) {
        if (!p.aggregate || opened || p.scalars || !kind(claim.metadata, Kind::Extent) ||
            std::find(p.aggregate->fields.begin(), p.aggregate->fields.end(), claim.owner) == p.aggregate->fields.end() ||
            std::none_of(p.prefixes.begin(), p.prefixes.end(),
                         [&](const PrefixResult& f) { return f.owner == claim.owner; }) ||
            std::any_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                        [&](const ExtentRelation& r) { return r.metadata == claim.metadata; }) ||
            !throughClaims.emplace(claim.owner, claim.metadata).second)
            return {"CR900", "invalid initialized-through postcondition"};
        metadataClaims[claim.metadata] = true;
    }
    std::vector<bool> indexed(p.slots.size());
    for (const auto& binding : p.indices) {
        if (p.scalars || !kind(binding.view, Kind::View) || !kind(binding.metadata, Kind::Extent) ||
            indexed[binding.view] || (p.aggregate && !metadataClaims[binding.metadata]))
            return {"CR900", "invalid captured view index"};
        indexed[binding.view] = true;
    }
    std::vector<bool> boundRequests(p.blocks.size());
    for (const auto& request : p.resizeSizes) {
        if (p.scalars || request.block >= p.blocks.size() || boundRequests[request.block] ||
            p.blocks[request.block].guard != Guard::Resize || !kind(request.metadata, Kind::Extent) ||
            (p.aggregate && !metadataClaims[request.metadata] &&
             std::none_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                          [&](const ExtentRelation& r) { return r.metadata == request.metadata; })))
            return {"CR900", "invalid conditional allocation size binding"};
        boundRequests[request.block] = true;
    }
    auto positiveLiteral = [&](unsigned symbol) -> const ExtentLiteral* {
        for (const auto& lit : p.literals)
            if (lit.symbol == symbol && lit.bytes > 0) return &lit;
        return nullptr;
    };
    std::vector<bool> claimed(p.slots.size());
    for (const auto& claim : p.prefixes) {
        const auto* literal = positiveLiteral(claim.symbol);
        if (!p.aggregate || opened || !kind(claim.owner, Kind::Owner) || claimed[claim.owner] ||
            (claim.owner != p.aggregate->root &&
             std::find(p.aggregate->fields.begin(), p.aggregate->fields.end(), claim.owner) == p.aggregate->fields.end()) ||
            !literal || claim.bytes > literal->bytes)
            return {"CR900", "invalid initialized-prefix result contract"};
        claimed[claim.owner] = true;
    }
    // Every nonnull result has one allocator contract for its future consumer.
    int returnedFamily = empty;
    for (const auto& s : p.slots)
        if (s.kind < Kind::Owner || s.kind > Kind::Facts)
            return {"CR900", "unknown slot kind"};
    for (const auto& block : p.blocks) {
        const bool valueSized = block.guard == Guard::TryAllocSized && p.exitRecord && block.extent < p.slots.size() &&
                                p.slots[block.extent].kind == Kind::Extent;
        if (block.guard == Guard::Query || block.guard == Guard::Compare) {
            // Exported-record construction, or a record provider's comparison with path facts (M2c).
            if ((!p.exitRecord && !(p.factsSlot && block.guard == Guard::Compare)) || block.successors.size() != 2 || block.allocator || block.destination || block.extent ||
                (block.guard == Guard::Query) != !block.compare.has_value() ||
                (block.guard == Guard::Compare && block.slot))
                return {"CR900", "invalid query or comparison terminator", block.line};
        } else if (block.compare) return {"CR900", "comparison operands outside a comparison", block.line};
        else if (block.guard != Guard::None &&
            ((block.guard != Guard::TryAlloc && block.guard != Guard::Present && block.guard != Guard::TryAllocWith && block.guard != Guard::TryAllocSized && block.guard != Guard::Replace && block.guard != Guard::Resize && block.guard != Guard::ResizeChild && block.guard != Guard::Dispatch) ||
             block.successors.size() != 2 || block.slot >= p.slots.size() ||
             (p.slots[block.slot].kind != Kind::Owner && !(block.guard == Guard::Present &&
              !p.localEntries.empty() && p.slots[block.slot].kind == Kind::Loan))))
            return {"CR900", "invalid guarded terminator", block.line};
        if ((block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized) &&
            (block.allocator >= p.slots.size() || p.slots[block.allocator].kind != Kind::Allocator))
            return {"CR900", "expected allocator parameter", block.line};
        if (block.guard == Guard::TryAllocSized && !valueSized && !positiveLiteral(block.extent))
            return {"CR900", "sized creation requires a positive target-width extent literal", block.line};
        if (opened && block.slot == p.aggregate->root &&
            (block.guard == Guard::TryAlloc || block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized))
            return {"CR900", "cannot rebind an opened root", block.line};
        if (block.guard == Guard::Resize) {
            if (p.scalars || !positiveLiteral(block.extent) || !kind(block.allocator, Kind::Allocator) ||
                !kind(block.destination, Kind::Owner) || block.slot == block.destination ||
                (block.resizeFailure != ResizeFailure::Preserve && block.resizeFailure != ResizeFailure::Consume))
                return {"CR900", "resize requires distinct owner slots, allocator and positive literal byte extent", block.line};
            if (p.aggregate) {
                const auto& g = *p.aggregate;
                if (block.slot == g.root || block.destination == g.root ||
                    std::find(g.fields.begin(), g.fields.end(), block.destination) != g.fields.end())
                    return {"CR900", "resize requires a byte allocation and a local result slot", block.line};
            }
        }
        if (block.guard == Guard::ResizeChild) {
            // M3 (Lean entryComposes): an exclusive receiver's premised child, through an allocator,
            // into a local owner, from the old and requested extent locals, with path facts.
            const auto& e = p.entryRecord;
            if (!e || !e->child || p.receiver != ReceiverMode::Exclusive || !p.factsSlot ||
                block.slot != e->child->slot || block.slot == block.destination ||
                !kind(block.allocator, Kind::Allocator) || !kind(block.destination, Kind::Owner) ||
                !kind(block.extent, Kind::Extent) || !kind(block.request, Kind::Extent))
                return {"CR900", "child resize requires an exclusive receiver's premised child, a local owner, an allocator and extent locals", block.line};
        }
        if (block.guard == Guard::Replace) {
            if (!opened || !kind(block.allocator, Kind::Allocator) || !kind(block.destination, Kind::Owner) ||
                !scalar(block.extent) || block.destination == p.aggregate->root ||
                std::find(p.aggregate->fields.begin(), p.aggregate->fields.end(), block.destination) != p.aggregate->fields.end() ||
                std::none_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                             [&](const ExtentRelation& r) { return r.field == block.slot; }))
                return {"CR900", "invalid replacement operands", block.line};
        }
        for (unsigned target : block.successors)
            if (target >= p.blocks.size()) return {"CR900", "invalid branch target"};
        for (const auto& i : block.instructions) {
            if (i.op == Op::ScalarSliceRead) {
                if (!p.scalars || !sliceLoans.count(i.b) || i.indexTerm >= p.scalars->terms.size() ||
                    p.scalars->terms[i.indexTerm].type != p.scalars->sizeType)
                    return {"CR900", "invalid symbolic read index or loan", i.line};
                for (const auto& candidate : p.blocks) for (const auto& source : candidate.instructions) {
                    if (source.b != i.b) continue;
                    if ((source.op == Op::ScalarSlice && (source.a != i.a ||
                            source.endTerm != i.endTerm || source.lengthTerm != i.lengthTerm)) ||
                        source.op == Op::Shared || source.op == Op::Exclusive)
                        return {"CR900", "symbolic read has an inconsistent loan origin", i.line};
                }
            }
            if (i.op == Op::ScalarSlice || i.op == Op::ScalarSliceRead) {
                if (!p.scalars || !p.aggregate || opened || !kind(i.a, Kind::Owner) || !kind(i.b, Kind::Loan) ||
                    !p.scalars->resultCounts.count(i.a) || p.scalars->resultCounts.at(i.a).second != 1 ||
                    i.endTerm >= p.scalars->terms.size() || i.lengthTerm >= p.scalars->terms.size() ||
                    p.scalars->terms[i.endTerm].type != p.scalars->sizeType ||
                    p.scalars->terms[i.lengthTerm].type != p.scalars->sizeType)
                    return {"CR900", "invalid symbolic slice operands", i.line};
                continue;
            }
            if (sliceLoans.count(i.a) && (i.op == Op::Read || i.op == Op::Write || i.op == Op::Shared || i.op == Op::Exclusive))
                return {"CR900", "use a typed symbolic slice read or end the loan", i.line};
            if (i.op == Op::ScalarByteWrite || i.op == Op::ScalarByteRead) {
                if (!p.scalars || !p.aggregate || opened || !kind(i.a, Kind::Owner) ||
                    !p.scalars->resultCounts.count(i.a) || p.scalars->resultCounts.at(i.a).second != 1 ||
                    i.b >= p.scalars->terms.size() || i.endTerm >= p.scalars->terms.size() ||
                    p.scalars->terms[i.b].type != p.scalars->sizeType ||
                    p.scalars->terms[i.endTerm].type != p.scalars->sizeType)
                    return {"CR900", "invalid typed byte access operands", i.line};
                continue;
            }
            if (i.op == Op::ScalarStore || i.op == Op::ScalarLoad) {
                if (!p.scalars || !p.aggregate || opened || i.a >= maxSlots || i.b >= p.scalars->terms.size())
                    return {"CR900", "invalid scalar field term", i.line};
                const auto& g = *p.scalars;
                const auto field = g.resultValues.find(i.a);
                const bool count = std::any_of(g.resultCounts.begin(),g.resultCounts.end(),
                    [&](const auto& pair) { return pair.second.first == i.a; });
                const auto& ty = g.terms[i.b].type;
                const bool offset = std::any_of(g.resultRooms.begin(), g.resultRooms.end(),
                    [&](const auto& claim) { return claim.first.second == i.a; });
                const bool length = std::any_of(g.resultInitialized.begin(), g.resultInitialized.end(),
                    [&](const auto& claim) { return claim.second == i.a; });
                if ((!count && !offset && !length && field == g.resultValues.end()) ||
                    ((count || offset || length) && ty != g.sizeType) ||
                    (field != g.resultValues.end() && ty != field->second.first))
                    return {"CR900", "scalar access differs from result field type", i.line};
                continue;
            }
            if (i.op == Op::ArgumentInt || i.op == Op::CallLocal || i.op == Op::DefineInt || i.op == Op::NotEqualInt || i.op == Op::DestroySizedValue || i.op == Op::ReleaseSized || i.op == Op::AllocatorCopy || i.op == Op::AllocatorRequire || i.op == Op::AllocatorInvalidate || i.op == Op::LoadMember || i.op == Op::StoreMember || i.op == Op::StorePointer || i.op == Op::TestPointer || i.op == Op::StoreDescriptor || i.op == Op::LoadDescriptor || i.op == Op::StoreRoot || i.op == Op::LoadRoot ||
                i.op == Op::ValueInput || i.op == Op::ValueSet || i.op == Op::StoreValue || i.op == Op::StoreFunction ||
                i.op == Op::LoadValue || i.op == Op::ValueArith || i.op == Op::ValueScale) continue; // Operand schema validated on entry.
            if (i.op == Op::CopyBytes) {
                // M5: the child an owner, the offset, length and end locals extent slots (admitted by the
                // exclusive receiver's authority, with the source premises, in the entry composition).
                if (!kind(i.a, Kind::Owner) || !kind(i.b, Kind::Extent) || !i.arith ||
                    !kind(static_cast<unsigned>(i.arith->first.second), Kind::Extent) ||
                    !kind(static_cast<unsigned>(i.arith->second.second), Kind::Extent))
                    return {"CR900", "invalid copy operands", i.line};
                continue;
            }
            if (i.op == Op::ExportRecord) {
                if (!p.exitRecord || i.a != p.exitRecord->root || i.b || &i != &block.instructions.back() || !block.successors.empty())
                    return {"CR900", "record export must terminate a returning block", i.line};
                continue;
            }
            if (i.op == Op::SetNull) {
                if (p.scalars || !(kind(i.a, Kind::Owner) || (!p.localEntries.empty() && kind(i.a,Kind::Loan))) || i.b || (opened && i.a == p.aggregate->root))
                    return {"CR900", "invalid null initialization", i.line};
                continue;
            }
            if (i.op == Op::ScalarEval) {
                if (!p.scalars || i.a >= p.scalars->terms.size() || i.b)
                    return {"CR900", "invalid evaluated scalar term", i.line};
                continue;
            }
            if (opened) {
                unsigned root = p.aggregate->root;
                if (i.op == Op::ExportNull || (exports(i.op) && p.aggregate->mode == PackageMode::Consume) ||
                    (i.op == Op::Move && (i.a == root || i.b == root)) ||
                    (i.op == Op::Alloc && i.a == root) ||
                    (i.a == root && p.aggregate->mode == PackageMode::Mutate &&
                     (i.op == Op::Destroy || i.op == Op::DestroyWith)))
                    return {"CR900", "operation incompatible with opened root contract", i.line};
            }
            if (i.op == Op::InitBytes || i.op == Op::ViewBind || i.op == Op::ViewPark || i.op == Op::ViewResume) {
                if ((i.op == Op::ViewBind && (!kind(i.a, Kind::Owner) || !kind(i.b, Kind::View))) ||
                    (i.op != Op::ViewBind && (!kind(i.a, Kind::View) || i.b)))
                    return {"CR900", "invalid view operand", i.line};
                continue;
            }
            if (i.op == Op::ExtentSet) {
                const bool valid = p.aggregate
                    ? scalar(i.a) && ((i.b < metadataClaims.size() && metadataClaims[i.b]) || std::any_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                        [&](const ExtentRelation& r) { return r.metadata == i.b; }))
                    : kind(i.a, Kind::Symbol) && described[i.a] && kind(i.b, Kind::Extent);
                if (!valid) return {"CR900", "invalid extent assignment", i.line};
                continue;
            }
            if (exports(i.op)) {
                if ((!hasInterface && !p.aggregate) || &i != &block.instructions.back() || !block.successors.empty())
                    return {"CR900", "interface export must terminate a returning block", i.line};
                if (i.op == Op::ExportAggregate) {
                    if (!p.aggregate || i.a != p.aggregate->root || i.b)
                        return {"CR900", "wrong owned result root", i.line};
                    continue;
                }
                if (p.aggregate && i.op != Op::ExportNull)
                    return {"CR900", "aggregate result requires aggregate export", i.line};
                if (i.op == Op::ExportNull) {
                    if (i.a || i.b) return {"CR900", "null export has no operands", i.line};
                    continue;
                }
            }
            if (i.op < Op::Alloc || i.op > Op::ExportWith || i.a >= p.slots.size() ||
                (binary(i.op) && i.b >= p.slots.size()))
                return {"CR900", "invalid instruction", i.line};
            if (i.op == Op::Export || i.op == Op::ExportWith) {
                const int family = i.op == Op::ExportWith ? allocatorTag(i.b) : owning;
                if (returnedFamily != empty && family != returnedFamily)
                    return {"CR900", "inconsistent allocator contracts on owning interface returns", i.line};
                returnedFamily = family;
            }
            const Kind a = p.slots[i.a].kind;
            if (!accepts(i.op, a, binary(i.op) ? p.slots[i.b].kind : a))
                return {"CR900", "invalid operand kind", i.line};
        }
    }
    return {};
}
bool borrowed(const Bindings& state, unsigned slot) {
    const int target = static_cast<int>(slot) + 2;
    return std::find(state.begin(), state.end(), target) != state.end() ||
           std::find(state.begin(), state.end(), -target) != state.end();
}
bool conflictingWriterAccess(const Bindings& state, unsigned backing, unsigned permission) {
    const int target = static_cast<int>(backing) + 2;
    for (unsigned slot = 0; slot < state.size(); ++slot)
        if (slot != permission && (state[slot] == target || state[slot] == -target))
            return true;
    return false;
}
bool isField(const AggregateResult& tree, unsigned slot) {
    return std::find(tree.fields.begin(), tree.fields.end(), slot) != tree.fields.end();
}
Result fieldAccess(const AggregateResult& tree, const Bindings& state, unsigned slot, unsigned line) {
    if (!isField(tree, slot)) return {};
    if (vacant(state[tree.root])) return {"CR001", "field of an absent owner", line};
    if (borrowed(state, tree.root)) return {"CR003", "field access conflicts with a parent loan", line};
    return {};
}
int extentValue(const Program& p, const State& s, unsigned slot) {
    return p.slots[slot].kind == Kind::Symbol ? static_cast<int>(slot) : s.extents[slot];
}
const ViewRange& viewRange(const Program& p, unsigned slot) {
    return *std::find_if(p.ranges.begin(), p.ranges.end(), [slot](const ViewRange& r) {
        return r.view == slot;
    });
}
std::optional<std::uint64_t> literalBytes(const Program& p, int token) {
    for (const auto& lit : p.literals)
        if (token == static_cast<int>(lit.symbol)) return lit.bytes;
    return std::nullopt;
}
void retireViews(Bindings& state, unsigned owner) {
    std::replace(state.begin(), state.end(), parkedTag(owner), empty);
}
Result activateView(const Program& p, State& current, unsigned owner, unsigned view, unsigned line) {
    auto& bindings = current.bindings;
    if (p.aggregate) {
        auto check = fieldAccess(*p.aggregate, bindings, owner, line);
        if (!check.code.empty()) return check;
    }
    if (vacant(bindings[owner])) return {"CR001", "view requires a live backing allocation", line};
    const auto& range = viewRange(p, view);
    const auto bytes = literalBytes(p, current.extents[owner]);
    if (!bytes || !containsBytes(*bytes, range.offset, range.length))
        return {"CR008", "view range not established within allocation extent", line};
    const int target = static_cast<int>(owner) + 2;
    for (unsigned slot = 0; slot < bindings.size(); ++slot) {
        const int binding = bindings[slot];
        if (binding != target && binding != -target) continue;
        if (!range.exclusive && binding == target) continue;
        if (p.slots[slot].kind == Kind::View) {
            const auto& other = viewRange(p, slot);
            // Both active intervals were validated against this allocation.
            // Subtract ordered offsets, avoiding an overflowing end address.
            if (disjointBytes(range, other))
                continue;
        }
        return {"CR003", "view overlaps a conflicting live permission", line};
    }
    bindings[view] = range.exclusive ? -target : target;
    return {};
}
State entryState(const Program& p) {
    State initial{Bindings(p.slots.size(), empty), std::vector<int>(p.slots.size(), unknownExtent),
                  std::vector<std::optional<std::uint64_t>>(p.slots.size())};
    if (p.aggregate && p.aggregate->mode && p.aggregate->mode != PackageMode::Construct) {
        const auto& g = *p.aggregate;
        const int family = g.allocator ? allocatorTag(*g.allocator) : owning;
        initial.bindings[g.root] = family;
        for (auto field : g.fields) initial.bindings[field] = family;
        for (const auto& r : g.extents) initial.extents[r.field] = initial.extents[r.metadata] = static_cast<int>(r.symbol);
    }
    if (!p.allocatorInstances.empty())
        for (unsigned slot = 0; slot < p.slots.size(); ++slot)
            if (p.slots[slot].kind == Kind::Allocator && !p.allocatorInstances.count(slot))
                initial.designations[slot] = std::nullopt;
    if (p.entryRecord) {
        // Entry premises E1-E7: one live record from the premised instance, with
        // its premised alignment and captured extent, its descriptor member, and
        // (when live) one installed child related to its extent member.
        const auto& e = *p.entryRecord;
        AllocationRecord record{e.instance,p.integerRecord->bytes,e.alignment,{}};
        record.incarnation = initial.nextIncarnation++;
        if (e.descriptor) record.descriptors[e.descriptor->first] = e.descriptor->second;
        // Symbolic scalar entry values (M2b): each declared member holds its own entry symbol,
        // which ranges over the member's type (size_t width).
        for (const auto& sc : e.scalars) {
            record.symbols[sc.member] = sc.symbol;
            initial.ranges[sc.symbol] = {0, p.sizeBits >= 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1};
        }
        // M2c: each `size` formal's symbol ranges over size_t, and its local denotes it.
        for (const auto& [ordinal, local, symbol] : p.inputValues) {
            initial.ranges[symbol] = {0, p.sizeBits >= 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1};
            if (local < initial.extents.size()) initial.extents[local] = static_cast<int>(symbol);
        }
        initial.bindings[e.root] = allocatorTag(e.instance);
        initial.extents[e.root] = static_cast<int>(e.key);
        initial.prefixes[e.root] = 0; // byte-backed storage with no initialized-byte claim
        if (e.child) {
            const auto& c = *e.child;
            initial.bindings[c.slot] = allocatorTag(e.instance);
            initial.prefixes[c.slot] = 0;
            AllocationRecord child{e.instance,0,std::nullopt,{}};
            child.incarnation = initial.nextIncarnation++;
            child.installed = std::make_tuple(record.incarnation,p.ownedFields.at(c.slot).first,p.ownedFields.at(c.slot).second);
            child.entryExtent = true;
            child.related = std::make_pair(record.incarnation,c.cap);
            if (e.initialized)  // M4: the declared initialized-prefix premise
                for (const auto& sc : e.scalars)
                    if (sc.member == *e.initialized) child.prefixBounds = std::vector<unsigned>{sc.symbol};
            initial.allocations.emplace(c.slot,std::move(child));
        }
#ifdef CRUST_FAULT_INJECTION
        // DC1 qualification only (crust-ir-fault): CRUST_REBASE_ROOT=k starts the borrowed receiver's root with
        // allocator k in its binding and its evidence (DirectRecord.lean `rebasePoint`); nothing else changes.
        if (const char* rebase = std::getenv("CRUST_REBASE_ROOT")) {
            const unsigned k = static_cast<unsigned>(std::strtoul(rebase, nullptr, 10));
            record.allocator = k;
            initial.bindings[e.root] = allocatorTag(k);
        }
#endif
        initial.allocations.emplace(e.root,std::move(record));
    }
    return initial;
}
// ---- Path arithmetic of record providers (M2c): the port of the Lean reference ----
// (ResourceCFG.lean: rowConst, rowUnit, operandRow, rangeRows, relationRows, conditionalRows,
// pathEntails with GraphArithmetic.close, pathContext, arithGoal, compareRows). Native arithmetic
// is checked __int128, and no wrapped or truncated coefficient is ever stored:
//   * inside elimination (closeRows), an overflowing derived row is dropped. Every derived row is a
//     nonnegative combination of premises, so dropping one only removes consequences: it can make
//     an infeasible system look undecided, never a feasible one infeasible;
//   * anywhere else (negated goals, the context, comparison facts, defining rows), an overflow
//     refuses: the entailment fails, or the operation is CR008.
// Lean has no machine bound (it drops derived rows of magnitude >= 2^512), so native can only refuse
// where Lean accepts, never the reverse. Graph rows have coefficients in {-2..2} and constants of at
// most 2^64 + 1, so the refusals outside elimination are unreachable from a valid graph.
using Row = std::vector<__int128>;
Row rowConst(const Program& p, __int128 c) { Row r(p.slots.size() + 1, 0); r[0] = c; return r; }
Row rowUnit(const Program& p, unsigned k) { Row r(p.slots.size() + 1, 0); if (k + 1 < r.size()) r[k + 1] = 1; return r; }
// a·x + b·y, column-wise over the shorter row (Lean zipWith); nullopt on overflow.
std::optional<Row> rowCombine(__int128 a, const Row& x, __int128 b, const Row& y) {
    Row r(std::min(x.size(), y.size()));
    for (size_t i = 0; i < r.size(); ++i) {
        __int128 u, v, w;
        if (__builtin_mul_overflow(a, x[i], &u) || __builtin_mul_overflow(b, y[i], &v) || __builtin_add_overflow(u, v, &w))
            return std::nullopt;
        r[i] = w;
    }
    return r;
}
std::optional<Row> rowSub(const Row& x, const Row& y) { return rowCombine(1, x, -1, y); }
bool constTail(const Row& r) { return std::all_of(r.begin() + (r.empty() ? 0 : 1), r.end(), [](__int128 c) { return c == 0; }); }
// GraphArithmetic.close: Fourier-Motzkin elimination over columns 1..n-1, within the Lean bounds
// (at most 96 premises; at most 1024 pairs per column); infeasible when a constant row c > 0 appears.
bool closeRows(const std::vector<Row>& premises) {
    if (premises.empty() || premises.size() > 96) return false;
    std::vector<Row> rs = premises;
    const size_t n = premises.front().size();
    for (size_t j = 1; j <= n; ++j) {
        for (const auto& r : rs)
            if (!r.empty() && constTail(r) && r[0] > 0) return true;
        if (j == n) return false;
        std::vector<Row> pos, neg, zero;
        for (const auto& r : rs) {
            const __int128 c = j < r.size() ? r[j] : 0;
            (c > 0 ? pos : c < 0 ? neg : zero).push_back(r);
        }
        if (pos.size() * neg.size() > 1024) return false;
        rs = std::move(zero);
        for (const auto& pr : pos)
            for (const auto& qr : neg) {
                const auto row = rowCombine(-qr[j], pr, pr[j], qr);
                if (!row || row->empty()) continue;
                if (constTail(*row) && (*row)[0] <= 0) continue;
                if (std::find(rs.begin(), rs.end(), *row) != rs.end()) continue;
                rs.push_back(*row);
            }
    }
    return false;
}
// Over the integers, not (r <= 0) is 1 - r <= 0; nullopt when a coefficient cannot be negated.
std::optional<Row> negatedGoal(const Row& r) {
    if (r.empty()) return Row{1};
    Row out(r.size());
    if (__builtin_sub_overflow((__int128)1, r[0], &out[0])) return std::nullopt;
    for (size_t i = 1; i < r.size(); ++i)
        if (__builtin_sub_overflow((__int128)0, r[i], &out[i])) return std::nullopt;
    return out;
}
// Equality substitution (M2d; Lean substituteRow, unitColumn, substituteOnce, substitute): before
// elimination, a row p whose exact negation is also present is an equality; with a coefficient ±1 at
// a variable column j (the last such), every other row x of p's width becomes x − (x[j]·p[j])·p, and
// p and its negation are dropped. Checked: an overflow leaves nothing entailed (nullopt).
std::optional<Row> negateRow(const Row& p) {
    Row out(p.size());
    for (size_t i = 0; i < p.size(); ++i)
        if (__builtin_sub_overflow((__int128)0, p[i], &out[i])) return std::nullopt;
    return out;
}
std::optional<Row> substituteRow(const Row& x, const Row& p, size_t j) {
    const __int128 xj = j < x.size() ? x[j] : 0, pj = j < p.size() ? p[j] : 0;
    __int128 t;
    if (__builtin_mul_overflow(xj, pj, &t)) return std::nullopt;
    Row out(std::min(x.size(), p.size()));
    for (size_t i = 0; i < out.size(); ++i) {
        __int128 u;
        if (__builtin_mul_overflow(t, p[i], &u) || __builtin_sub_overflow(x[i], u, &out[i])) return std::nullopt;
    }
    return out;
}
std::optional<size_t> unitColumn(const Row& p) {
    for (size_t j = p.size(); j-- > 1;)
        if (p[j] == 1 || p[j] == -1) return j;
    return std::nullopt;
}
// nullopt: an overflow (nothing entailed); otherwise the rows after one substitution, or unchanged.
std::optional<std::pair<bool, std::vector<Row>>> substituteOnce(const std::vector<Row>& rows) {
    for (const auto& p : rows) {
        const auto q = negateRow(p);
        if (!q) return std::nullopt;
        const auto j = unitColumn(p);
        if (!j || std::find(rows.begin(), rows.end(), *q) == rows.end()) continue;
        std::vector<Row> next;
        for (const auto& x : rows) {
            if (x == p || x == *q) continue;
            if (x.size() != p.size()) { next.push_back(x); continue; }
            const auto y = substituteRow(x, p, *j);
            if (!y) return std::nullopt;
            next.push_back(*y);
        }
        return std::make_pair(true, std::move(next));
    }
    return std::make_pair(false, rows);
}
std::optional<std::vector<Row>> substitute(size_t fuel, std::vector<Row> rows) {
    for (; fuel > 0; --fuel) {
        auto step = substituteOnce(rows);
        if (!step) return std::nullopt;
        if (!step->first) break;
        rows = std::move(step->second);
    }
    return rows;
}
// pathEntails: the goal row is a nonpositive constant, or its negation makes the context infeasible
// (after equality substitution).
bool pathEntails(const std::vector<Row>& ctx, const Row& r) {
    if (!r.empty() && constTail(r) && r[0] <= 0) return true;
    const auto negated = negatedGoal(r);
    if (!negated) return false;
    std::vector<Row> premises{*negated};
    premises.insert(premises.end(), ctx.begin(), ctx.end());
    // Primary (M2d): equality substitution, then elimination.
    const auto substituted = substitute(ctx.size() + 1, premises);
    if (substituted && closeRows(*substituted)) return true;
    // Fallback (Lean pathEntails): plain elimination over the original premises, under the same
    // premise, per-step pair and coefficient limits. At most these two bounded attempts.
    return closeRows(premises);
}
std::optional<unsigned> entrySymbolOf(const Program& p, unsigned member) {
    if (!p.entryRecord) return std::nullopt;
    for (const auto& sc : p.entryRecord->scalars) if (sc.member == member) return sc.symbol;
    return std::nullopt;
}
// nullopt (no context: nothing is entailed) if any row cannot be formed exactly.
std::optional<std::vector<Row>> pathContext(const Program& p, const State& s) {
    std::vector<Row> base = s.facts;
    for (const auto& [k, range] : s.ranges) {
        const auto lo = rowSub(rowConst(p, range.first), rowUnit(p, k));
        const auto hi = rowSub(rowUnit(p, k), rowConst(p, range.second));
        if (!lo || !hi) return std::nullopt;
        base.push_back(*lo);
        base.push_back(*hi);
    }
    std::vector<std::pair<Row,Row>> conditional;
    if (p.entryRecord)
        for (const auto& r : p.entryRecord->relations) {
            const auto a = entrySymbolOf(p, r.a), b = entrySymbolOf(p, r.b);
            if (!a || !b) continue;
            const auto row = rowSub(rowUnit(p, *a), rowUnit(p, *b));
            if (!row) return std::nullopt;
            if (!r.ifPositive) { base.push_back(*row); continue; }
            if (const auto x = entrySymbolOf(p, *r.ifPositive)) {
                const auto cond = rowSub(rowConst(p, 1), rowUnit(p, *x));
                if (!cond) return std::nullopt;
                conditional.push_back({*cond, *row});
            }
        }
    std::vector<Row> ctx = base;
    for (const auto& [cond, row] : conditional)
        if (pathEntails(base, cond)) ctx.push_back(row);
    return ctx;
}
bool pathEntails(const Program& p, const State& s, const Row& goal) {
    const auto ctx = pathContext(p, s);
    return ctx && pathEntails(*ctx, goal);
}
// operandRow: a constant, an extent literal, or a ranged symbol.
std::optional<Row> operandRow(const Program& p, const State& s, const std::pair<bool,std::uint64_t>& o) {
    if (!o.first) return rowConst(p, static_cast<__int128>(o.second));
    if (o.second >= p.slots.size() || p.slots[o.second].kind != Kind::Extent) return std::nullopt;
    const int value = s.extents[o.second];
    if (value == unknownExtent) return std::nullopt;
    if (const auto bytes = literalBytes(p, value)) return rowConst(p, static_cast<__int128>(*bytes));
    if (!s.ranges.count(static_cast<unsigned>(value))) return std::nullopt;
    return rowUnit(p, static_cast<unsigned>(value));
}
__int128 sizeMax(const Program& p) { return (((__int128)1) << p.sizeBits) - 1; }
// The rows `l op r` adds; nullopt if one cannot be formed exactly.
std::optional<std::vector<Row>> compareRows(const Program& p, const std::string& op, const Row& l, const Row& r) {
    const auto d = rowSub(l, r);
    const auto nd = d ? rowCombine(-1, *d, 0, *d) : std::nullopt;
    if (!d || !nd) return std::nullopt;
    if (op == "gt") { const auto x = rowCombine(1, *nd, 1, rowConst(p, 1)); if (!x) return std::nullopt; return std::vector<Row>{*x}; }
    if (op == "ge") return std::vector<Row>{*nd};
    if (op == "lt") { const auto x = rowCombine(1, *d, 1, rowConst(p, 1)); if (!x) return std::nullopt; return std::vector<Row>{*x}; }
    if (op == "le") return std::vector<Row>{*d};
    if (op == "eq") return std::vector<Row>{*d, *nd};
    return std::vector<Row>{};
}
std::string negateCmp(const std::string& op) {
    return op == "gt" ? "le" : op == "le" ? "gt" : op == "ge" ? "lt" : op == "lt" ? "ge" : op == "eq" ? "ne" : "eq";
}
std::string int128String(__int128 v) {
    if (v == 0) return "0";
    const bool negative = v < 0;
    unsigned __int128 u = negative ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
    std::string digits;
    while (u) { digits.insert(digits.begin(), char('0' + int(u % 10))); u /= 10; }
    return (negative ? "-" : "") + digits;
}
// Lean canonRow: nonzero coefficients by slot, then the constant.
std::string canonRow(const Row& r) {
    std::string terms;
    for (size_t i = 1; i < r.size(); ++i)
        if (r[i]) terms += (terms.empty() ? "" : ",") + std::to_string(i - 1) + "*" + int128String(r[i]);
    return terms + "|" + int128String(r.empty() ? 0 : r[0]);
}

}  // namespace

// The elimination probe (crust-ir --close-rows): one affine row per line, `c a0 a1 ...` meaning
// c + sum(ai * xi) <= 0, decimal integers with an optional leading '-'. Prints `infeasible` when
// closeRows derives a contradiction, `undecided` otherwise, `malformed` for input that is not rows of
// one width or a coefficient outside __int128. Qualification only: it exercises the coefficient and
// premise limits directly (tests/contracts/path_arithmetic/elimination.py).
std::string closeProbe(std::istream& in) {
    std::vector<Row> rows;
    std::string line;
    while (std::getline(in, line)) {
        Row row;
        size_t k = 0;
        while (k < line.size()) {
            while (k < line.size() && line[k] == ' ') ++k;
            if (k == line.size()) break;
            const bool negative = line[k] == '-';
            if (negative) ++k;
            if (k == line.size() || line[k] < '0' || line[k] > '9') return "malformed";
            __int128 v = 0;
            for (; k < line.size() && line[k] != ' '; ++k) {
                if (line[k] < '0' || line[k] > '9') return "malformed";
                if (__builtin_mul_overflow(v, (__int128)10, &v) ||
                    __builtin_add_overflow(v, (__int128)(negative ? -(line[k] - '0') : line[k] - '0'), &v))
                    return "malformed";
            }
            row.push_back(v);
        }
        if (row.empty()) continue;
        if (!rows.empty() && row.size() != rows.front().size()) return "malformed";
        rows.push_back(std::move(row));
    }
    return closeRows(rows) ? "infeasible" : "undecided";
}
// Qualification probe of the entailment (pathEntails): the first row is the goal, the rest the
// premises. Which attempt establishes it: the constant goal or the primary (substitution) attempt
// ("primary"), only the plain-elimination fallback ("fallback"), or neither ("undecided").
std::string entailsProbe(std::istream& in) {
    std::stringstream copy;
    copy << in.rdbuf();
    std::vector<Row> rows;
    {
        std::string text = copy.str(), line;
        std::istringstream lines(text);
        while (std::getline(lines, line)) {
            std::istringstream one(line + "\n");
            Row row;
            std::string word;
            std::istringstream words(line);
            while (words >> word) {
                __int128 v = 0;
                const bool negative = word[0] == '-';
                const size_t start = negative ? 1 : 0;
                if (start == word.size()) return "malformed";
                for (size_t k = start; k < word.size(); ++k) {
                    if (word[k] < '0' || word[k] > '9') return "malformed";
                    if (__builtin_mul_overflow(v, (__int128)10, &v) ||
                        __builtin_add_overflow(v, (__int128)(negative ? -(word[k] - '0') : word[k] - '0'), &v))
                        return "malformed";
                }
                row.push_back(v);
            }
            if (row.empty()) continue;
            if (!rows.empty() && row.size() != rows.front().size()) return "malformed";
            rows.push_back(std::move(row));
        }
    }
    if (rows.empty()) return "malformed";
    const Row goal = rows.front();
    const std::vector<Row> ctx(rows.begin() + 1, rows.end());
    if (!goal.empty() && constTail(goal) && goal[0] <= 0) return "primary";
    const auto negated = negatedGoal(goal);
    if (!negated) return "undecided";
    std::vector<Row> premises{*negated};
    premises.insert(premises.end(), ctx.begin(), ctx.end());
    const auto substituted = substitute(ctx.size() + 1, premises);
    if (substituted && closeRows(*substituted)) return "primary";
    return closeRows(premises) ? "fallback" : "undecided";
}

namespace {
std::vector<State> entryStates(const Program& p) {
    std::vector<State> states{entryState(p)};
    if (p.entryRecord && p.entryRecord->child && p.entryRecord->child->nullable) {
        // E5: the owned child may instead be null, owning nothing.
        State null = states.front();
        const unsigned child = p.entryRecord->child->slot;
        null.bindings[child] = knownNull;
        null.allocations.erase(child);
        null.prefixes[child].reset();
        states.push_back(std::move(null));
    }
    return states;
}
Result step(const Program& p, const Instruction& i, State& current,
            std::optional<DefinitionSite> site = {}) {
    if (i.op == Op::NotEqualInt) {
        const auto [left,right] = *i.operands;
        auto a = current.definitions.find({left.block,left.instruction});
        auto b = current.definitions.find({right.block,right.instruction});
        if (!site || a == current.definitions.end() || b == current.definitions.end())
            return {"CR008","comparison uses an unexecuted definition",i.line};
        current.definitions[{site->block,site->instruction}] = a->second != b->second;
        return {};
    }
    if (i.op == Op::DefineInt) {
        if (!site || !i.literal) return {"CR900", "missing executed scalar definition", i.line};
        current.definitions[{site->block,site->instruction}] = *i.literal;
        return {};
    }
    if (i.op == Op::ValueInput) {
        // The converted input is one immutable token, produced once, spanning
        // every value of its target width.
        if (current.ranges.count(i.b)) return {"CR008", "input token produced twice on one path", i.line};
        const auto bits = p.tokens.at(i.b);
        current.ranges[i.b] = {0, bits == 64 ? UINT64_MAX : (std::uint64_t{1} << bits) - 1};
        current.extents[i.a] = static_cast<int>(i.b);
        return {};
    }
    if (i.op == Op::ValueArith) {
        // A checked unsigned addition or subtraction (M2c): the result must be established
        // representable from the facts at this point; the fresh symbol `b` is then defined by it.
        const auto ra = operandRow(p, current, i.arith->first), rb = operandRow(p, current, i.arith->second);
        if (!ra || !rb) return {"CR001", "arithmetic on an unassigned or unranged value", i.line};
        const auto sum = rowCombine(1, *ra, 1, *rb);
        const auto difference = rowSub(*ra, *rb);
        const auto goal = i.add ? (sum ? rowSub(*sum, rowConst(p, sizeMax(p))) : std::nullopt) : rowSub(*rb, *ra);
        if (!goal || !pathEntails(p, current, *goal))
            return {"CR008", i.add ? "unsigned addition not established without wrap" :
                                     "unsigned subtraction not established without wrap", i.line};
        if (current.ranges.count(i.b)) return {"CR008", "checked result symbol already defined on this path", i.line};
        const auto result = i.add ? sum : difference;
        const auto below = result ? rowSub(rowUnit(p, i.b), *result) : std::nullopt;
        const auto above = result ? rowSub(*result, rowUnit(p, i.b)) : std::nullopt;
        if (!below || !above) return {"CR008", "checked result outside the verifier's bounds", i.line};
        current.facts.push_back(*below);
        current.facts.push_back(*above);
        current.ranges[i.b] = {0, p.sizeBits >= 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1};
        current.extents[i.a] = static_cast<int>(i.b);
        return {};
    }
    if (i.op == Op::CopyBytes) {
        // M5 (Lean apply .copyBytes, copyObligations): an exclusive receiver's premised child, live and
        // not lent; declared source premises; no replacement pending; end = off + n, n <= L, end <= cap
        // and off <= every prefix bound, entailed by the path facts. The prefix evidence then stays the old
        // one when end is entailed at most every old bound, and otherwise becomes [end].
        const auto& e = p.entryRecord;
        const unsigned src = static_cast<unsigned>(*i.literal);
        if (!e || !e->child || p.receiver != ReceiverMode::Exclusive || e->child->slot != i.a ||
            current.bindings[i.a] < firstAllocatorTag || current.bindings[i.a] >= firstParkedTag ||
            borrowed(current.bindings, i.a))
            return {"CR003", "copy requires the exclusive receiver's live, unlent owned child", i.line};
        const auto region = p.sourceRegions.find(src);
        if (region == p.sourceRegions.end() || !p.sourceDisjoint.count(src) || !p.sourceUnshared.count(src))
            return {"CR008", "copy from a byte source without its declared region, disjointness and exclusivity premises", i.line};
        if (current.pending) return {"CR003", "copy while a child replacement is pending", i.line};
        const auto length = std::find_if(p.inputValues.begin(), p.inputValues.end(),
                                         [&](const auto& v) { return v[0] == region->second; });
        const auto ro = operandRow(p, current, {true, i.arith->first.second});
        const auto rn = operandRow(p, current, {true, i.arith->second.second});
        const auto re = operandRow(p, current, {true, i.b});
        const int k = current.extents[i.b];
        auto child = current.allocations.find(i.a);
        if (length == p.inputValues.end() || !ro || !rn || !re || k == unknownExtent || child == current.allocations.end())
            return {"CR001", "copy of an unassigned value or an unbound source length", i.line};
        if (!child->second.prefixBounds || child->second.prefixBounds->empty())
            return {"CR008", "copy into a child without initialized-prefix evidence (a gap)", i.line};
        const auto symbolRow = [&](unsigned s) {
            const auto bytes = literalBytes(p, static_cast<int>(s));
            return bytes ? rowConst(p, static_cast<__int128>(*bytes)) : rowUnit(p, s);
        };
        std::optional<Row> cap;
        std::vector<Row> bounds;
        for (unsigned s : *child->second.prefixBounds) bounds.push_back(symbolRow(s));
        if (child->second.captured) {
            cap = symbolRow(*child->second.captured);
            bounds.push_back(*cap);
        } else {
            const auto root = current.allocations.find(e->root);
            if (root == current.allocations.end() ||
                child->second.related != std::make_optional(std::make_pair(root->second.incarnation, e->child->cap)))
                return {"CR008", "copy into a child whose extent is not related to its extent member", i.line};
            const auto& record = root->second;
            if (const auto sym = record.symbols.find(e->child->cap); sym != record.symbols.end()) cap = symbolRow(sym->second);
            else if (const auto cell = record.cells.find(e->child->cap); cell != record.cells.end())
                cap = rowConst(p, static_cast<__int128>(cell->second));
            if (!cap) return {"CR008", "copy into a child with no current extent value", i.line};
        }
        const auto ctx = pathContext(p, current);
        if (!ctx) return {"CR008", "copy without path facts", i.line};
        const auto entails = [&](const std::optional<Row>& goal) { return goal && pathEntails(*ctx, *goal); };
        const auto sum = rowCombine(1, *ro, 1, *rn);
        if (!sum || !entails(rowSub(*re, *sum)) || !entails(rowSub(*sum, *re)))
            return {"CR008", "copy end is not the checked offset plus length", i.line};
        if (!entails(rowSub(*rn, rowUnit(p, length->at(2)))))
            return {"CR008", "copy length not established within the source's declared extent", i.line};
        if (!entails(rowSub(*re, *cap)))
            return {"CR008", "copy end not established within the destination's extent", i.line};
        if (!std::all_of(bounds.begin(), bounds.end(), [&](const Row& b) { return entails(rowSub(*ro, b)); }))
            return {"CR008", "copy offset not established within the initialized prefix (a gap)", i.line};
        const bool stronger = std::all_of(bounds.begin(), bounds.end(), [&](const Row& b) { return entails(rowSub(*re, b)); });
        if (!stronger) child->second.prefixBounds = std::vector<unsigned>{static_cast<unsigned>(k)};
        return {};
    }
    if (i.op == Op::ValueScale) {
        // M2d: `a * k`, checked (the product must be established representable), or `a / k`, the exact
        // unsigned quotient (k·d <= a <= k·d + k - 1, and d = c / k for a constant c). Lean scaleRows.
        const auto ra = operandRow(p, current, i.arith->first);
        if (!ra) return {"CR001", "arithmetic on an unassigned or unranged value", i.line};
        const __int128 k = static_cast<__int128>(i.arith->second.second);
        if (k <= 0 || k > sizeMax(p)) return {"CR900", "scaling constant outside its type", i.line};
        const auto scaled = rowCombine(k, *ra, 0, *ra);
        if (i.mul) {
            const auto goal = scaled ? rowSub(*scaled, rowConst(p, sizeMax(p))) : std::nullopt;
            if (!goal || !pathEntails(p, current, *goal))
                return {"CR008", "unsigned multiplication not established without wrap", i.line};
        }
        if (current.ranges.count(i.b)) return {"CR008", "checked result symbol already defined on this path", i.line};
        const Row unit = rowUnit(p, i.b);
        std::vector<std::optional<Row>> rows;
        if (i.mul) {
            rows.push_back(scaled ? rowSub(unit, *scaled) : std::nullopt);
            rows.push_back(scaled ? rowSub(*scaled, unit) : std::nullopt);
        } else {
            const auto kd = rowCombine(k, unit, 0, unit);
            const auto low = kd ? rowSub(*ra, *kd) : std::nullopt;
            rows.push_back(kd ? rowSub(*kd, *ra) : std::nullopt);
            rows.push_back(low ? rowSub(*low, rowConst(p, k - 1)) : std::nullopt);
            if (constTail(*ra) && !ra->empty()) {
                const __int128 q = (*ra)[0] / k;  // a nonnegative constant: the floor
                rows.push_back(rowSub(unit, rowConst(p, q)));
                rows.push_back(rowSub(rowConst(p, q), unit));
            }
        }
        for (const auto& r : rows)
            if (!r) return {"CR008", "checked result outside the verifier's bounds", i.line};
        for (const auto& r : rows) current.facts.push_back(*r);
        current.ranges[i.b] = {0, p.sizeBits >= 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1};
        current.extents[i.a] = static_cast<int>(i.b);
        return {};
    }
    if (i.op == Op::ValueSet) {
        // A scalar local denotes an immutable symbol; reassignment rebinds the
        // local, never the symbol a captured extent already names.
        const int value = extentValue(p, current, i.b);
        if (value == unknownExtent) return {"CR001", "assignment from an unassigned value", i.line};
        current.extents[i.a] = value;
        return {};
    }
    if (i.op == Op::StoreMember || i.op == Op::LoadMember || i.op == Op::StoreRoot || i.op == Op::LoadRoot ||
        i.op == Op::StorePointer || i.op == Op::TestPointer || i.op == Op::StoreDescriptor || i.op == Op::LoadDescriptor ||
        i.op == Op::StoreValue || i.op == Op::StoreFunction || i.op == Op::LoadValue) {
        const bool write = i.op == Op::StoreMember || i.op == Op::StoreRoot || i.op == Op::StorePointer ||
                           i.op == Op::StoreDescriptor || i.op == Op::StoreValue || i.op == Op::StoreFunction;
        unsigned backing = i.a;
        if (p.slots[i.a].kind == Kind::Loan) {
            const int loan = current.bindings[i.a];
            const int origin = (write ? -loan : loan) - 2;
            if (origin < 0 || static_cast<unsigned>(origin) >= current.bindings.size() ||
                p.slots[origin].kind != Kind::Owner || (write && borrowed(current.bindings,i.a)))
                return {"CR003", "typed access requires a current direct permission", i.line};
            backing = static_cast<unsigned>(origin);
        }
        // With owned fields, typed cells belong to the record root only.
        if (p.aggregate && !i.rootScalar && backing != p.aggregate->root)
            return {"CR003", "typed access outside the record root", i.line};
        if (write && conflictingWriterAccess(current.bindings,backing,i.a))
            return {"CR003", "typed write conflicts with another live permission", i.line};
        const int family = current.bindings[backing] - firstAllocatorTag;
        const auto allocation = current.allocations.find(backing);
        const auto extent = i.rootScalar ? i.rootScalar->bits/8 : p.integerRecord->bytes;
        const auto align = i.rootScalar ? i.rootScalar->alignment : p.integerRecord->alignment;
        if (family < 0 || allocation == current.allocations.end() ||
            allocation->second.allocator != static_cast<unsigned>(family) ||
            allocation->second.extent < extent || !allocation->second.alignment ||
            !*allocation->second.alignment || *allocation->second.alignment % align)
            return {"CR008", "typed access lacks live aligned record storage", i.line};
        std::optional<unsigned> member;
        if (i.rootScalar) {
            const auto& f = i.rootScalar->field;
            const auto parent = current.allocations.find(f.receiver);
            if (parent == current.allocations.end() || borrowed(current.bindings,f.receiver) ||
                borrowed(current.bindings,backing) ||
                allocation->second.installed != std::make_tuple(parent->second.incarnation,f.record,f.member))
                return {"CR003","scalar access lacks a current accessible owned field",i.line};
        } else member = i.projection->member;
        auto& cells = allocation->second.cells;
        auto& pointers = allocation->second.pointers;
        if (i.op == Op::StoreFunction) {
            allocation->second.functions[*member] = static_cast<std::uint64_t>(*i.literal);
            return {};
        }
        if (i.op == Op::StoreValue) {
            const int value = current.extents[i.b];
            if (value == unknownExtent) return {"CR001", "member store of an unassigned value", i.line};
            // M3 (Lean storeValueBookkeeping): with a replacement pending, only its discharge, the
            // installed replacement's captured extent stored into the receiver's extent member.
            if (current.pending) {
                const auto& pr = *current.pending;
                const auto& e = *p.entryRecord;
                const auto replacement = current.allocations.find(pr.child);
                if (!e.child || e.child->slot != pr.child || *member != e.child->cap || backing != e.root ||
                    replacement == current.allocations.end() || replacement->second.incarnation != pr.replacement ||
                    current.bindings[pr.child] != allocatorTag(pr.instance) || current.extents[pr.child] != value)
                    return {"CR008", "a value store during a pending replacement must store the installed replacement's captured extent into its extent member", i.line};
            }
            const auto inc = allocation->second.incarnation;
            cells.erase(member);
            allocation->second.symbols[*member] = static_cast<unsigned>(value);
            for (auto& [slot, other] : current.allocations)
                if (other.related && *other.related == std::make_pair(inc,*member))
                    other.related.reset();
            // Establish the extent relation of the owned field whose declared extent
            // member this is, when that child is installed in this record lifetime
            // and was captured with exactly the stored symbol.
            for (const auto& [child, extent] : p.ownedExtents) {
                if (extent.second != *member) continue;
                const auto field = p.ownedFields.find(child);
                const auto c = current.allocations.find(child);
                if (field == p.ownedFields.end() || c == current.allocations.end() || current.extents[child] != value ||
                    c->second.installed != std::make_tuple(inc,field->second.first,field->second.second)) continue;
                c->second.related = std::make_pair(inc,*member);
            }
            if (current.pending) {
                const auto pr = *current.pending;
                const auto& field = p.ownedFields.at(pr.child);
                auto& replacement = current.allocations.at(pr.child);
                replacement.installed = std::make_tuple(pr.receiver, field.first, field.second);
                replacement.related = std::make_pair(pr.receiver, *member);
                if (replacement.prefixBounds) replacement.prefixBounds->push_back(static_cast<unsigned>(value));
                current.pending.reset();
            }
            return {};
        }
        if (i.op == Op::StorePointer) {
            pointers[*member] = *i.literal != 0;
            return {};
        }
        auto& descriptors = allocation->second.descriptors;
        if (i.op == Op::StoreDescriptor) {
            descriptors[*member] = i.b;
            return {};
        }
        if (i.op == Op::LoadValue) {
            // The member must hold the claimed symbol; the local then denotes it.
            const auto cell = allocation->second.symbols.find(*member);
            if (cell == allocation->second.symbols.end())
                return {"CR008", "value load requires a symbolic member", i.line};
            if (cell->second != static_cast<unsigned>(*i.literal))
                return {"CR008", "value load claims another symbol", i.line};
            current.extents[i.b] = static_cast<int>(cell->second);
            return {};
        }
        if (i.op == Op::LoadDescriptor) {
            const auto cell = descriptors.find(*member);
            if (cell == descriptors.end())
                return {"CR008", "descriptor load requires an initialized member", i.line};
            if (cell->second != i.b)
                return {"CR006", "descriptor member references other descriptor storage", i.line};
            return {};
        }
        if (i.op == Op::TestPointer) {
            const auto cell = pointers.find(*member);
            if (!site || cell == pointers.end())
                return {"CR008", "pointer test requires an initialized member", i.line};
            current.definitions[{site->block,site->instruction}] = cell->second ? 1 : 0;
            return {};
        }
        if (write) {
            const auto rhs = current.definitions.find({i.value->block,i.value->instruction});
            if (rhs == current.definitions.end())
                return {"CR003", "store lacks an executed operand or exclusive authority", i.line};
            if (member) {
                // Value-preserving store: the operand must be representable in
                // the member's declared type; an unsigned wrap is refused.
                const auto& m = p.integerRecord->members[*member];
                const bool isSigned = m.type == "int" || m.type == "long" || m.type == "llong";
                const std::int64_t v = rhs->second;
                const bool fitsMember = isSigned
                    ? (m.bits == 64 || (v >= -(std::int64_t(1) << (m.bits-1)) && v < (std::int64_t(1) << (m.bits-1))))
                    : (v >= 0 && (m.bits == 64 || v < (std::int64_t(1) << m.bits)));
                if (!fitsMember)
                    return {"CR008", "member store does not preserve its value in the declared type", i.line};
            }
            cells[member] = rhs->second;
            if (member) allocation->second.symbols.erase(*member);
            // A write to an extent member ends every entry relation that names it.
            for (auto& [slot, other] : current.allocations)
                if (other.related && *other.related == std::make_pair(allocation->second.incarnation,*member))
                    other.related.reset();
        } else {
            if (!site || !cells.count(member))
                return {"CR008", "typed load requires an initialized member", i.line};
            current.definitions[{site->block,site->instruction}] = cells.at(member);
        }
        return {};
    }
    if (i.op == Op::AllocatorCopy) {
        // Declaration-bound copy: the destination designates the source's instance.
        current.designations[i.b] = designated(current, i.a);
        return {};
    }
    if (i.op == Op::AllocatorRequire) {
        const auto instance = designated(current, i.a);
        if (!instance)
            return {"CR006", "acquisition descriptor '" + p.slots[i.a].name + "' designates no established allocator instance", i.line};
        if (*instance != i.b)
            return {"CR006", "acquisition descriptor '" + p.slots[i.a].name + "' designates instance '" +
                    p.slots[*instance].name + "', not '" + p.slots[i.b].name + "'", i.line};
        return {};
    }
    if (i.op == Op::AllocatorInvalidate) {
        // A write to descriptor storage establishes no instance relationship.
        current.designations[i.a] = std::nullopt;
        return {};
    }
    if (i.op == Op::ReleaseSized) {
        const auto instance = designated(current, i.b);
        if (!instance)
            return {"CR006", "release descriptor '" + p.slots[i.b].name + "' designates no established allocator instance", i.line};
        const auto size = i.value ? current.definitions.find({i.value->block,i.value->instruction}) : current.definitions.end();
        const auto offset = current.definitions.find({i.offset->block,i.offset->instruction});
        if ((i.value && size == current.definitions.end()) || offset == current.definitions.end())
            return {"CR008", "sized release uses an unexecuted operand", i.line};
        const auto allocation = current.allocations.find(i.a);
        if (allocation == current.allocations.end() || vacant(current.bindings[i.a]))
            return {"CR001", p.slots[i.a].name + " has no live allocation lifetime to release", i.line};
        if (allocation->second.allocator != *instance)
            return {"CR006", "release through allocator instance '" + p.slots[*instance].name +
                    "' differs from acquiring instance '" + p.slots[allocation->second.allocator].name + "'", i.line};
        if (offset->second != 0)
            return {"CR006", "released pointer is not the captured allocation base", i.line};
        if (i.projection) {
            // The size is the authoritative extent member of the record that owns
            // this child, valid only while the entry relation still holds.
            const auto parent = p.aggregate ? current.allocations.find(p.aggregate->root) : current.allocations.end();
            if (parent == current.allocations.end() || !allocation->second.related || !allocation->second.installed ||
                *allocation->second.related != std::make_pair(parent->second.incarnation,i.projection->member) ||
                std::get<0>(*allocation->second.installed) != parent->second.incarnation)
                return {"CR008", "release size is not the related extent member of the owning record", i.line};
        } else if (allocation->second.entryExtent || allocation->second.token || size->second < 0 ||
                   static_cast<std::uint64_t>(size->second) != allocation->second.extent)
            // A symbolic captured extent (an entry child's, or an input token's) is
            // not a known constant: its numeric field is not extent evidence, and
            // only the related extent member above can release it.
            return {"CR008", "executed release size differs from captured allocation extent", i.line};
        return step(p, Instruction{Op::DestroyWith,i.a,*instance,i.line}, current);
    }
    if (i.op == Op::DestroySizedValue) {
        const auto operand = current.definitions.find({i.value->block,i.value->instruction});
        const auto allocation = current.allocations.find(i.a);
        if (operand == current.definitions.end() || operand->second < 0 || allocation == current.allocations.end() ||
            allocation->second.entryExtent || allocation->second.token ||
            allocation->second.allocator != i.b || static_cast<std::uint64_t>(operand->second) != allocation->second.extent)
            return {"CR008", "executed size differs from live allocation extent", i.line};
        return step(p, Instruction{Op::DestroyWith,i.a,i.b,i.line}, current);
    }
    if (i.op == Op::ScalarSliceRead) {
        if (current.bindings[i.b] != static_cast<int>(i.a) + 2)
            return {"CR003", "symbolic read requires an active loan of this backing", i.line};
        return step(p, Instruction{Op::Read, i.b, 0, i.line}, current);
    }
    if (i.op == Op::ScalarSlice)
        return step(p, Instruction{Op::Shared, i.a, i.b, i.line}, current);
    if (i.op == Op::ScalarByteRead || i.op == Op::ScalarByteWrite) {
        // This is the permission projection only. The arithmetic checker must
        // additionally establish initialized coverage and the exact interval.
        return step(p, Instruction{i.op == Op::ScalarByteRead ? Op::Read : Op::Write, i.a, 0, i.line}, current);
    }
    if (i.op == Op::ScalarEval) return {};
    if (i.op == Op::ScalarStore || i.op == Op::ScalarLoad) {
        const auto root = p.aggregate->root;
        if (vacant(current.bindings[root]) || borrowed(current.bindings, root))
            return {"CR003", "scalar field access requires exclusive live root", i.line};
        return {};
    }
    auto& state = current.bindings;
    if (i.op == Op::ViewBind) {
        if (state[i.b] != empty) return {"CR002", "occupied view destination", i.line};
        for (const auto& binding : p.indices) {
            if (binding.view != i.b) continue;
            const auto offset = literalBytes(p, current.extents[binding.metadata]);
            if (!offset || *offset != viewRange(p, i.b).offset)
                return {"CR008", "view offset differs from current scalar metadata", i.line};
            if (p.aggregate && (vacant(state[p.aggregate->root]) || borrowed(state, p.aggregate->root)))
                return {"CR003", "view index requires accessible aggregate metadata", i.line};
        }
        return activateView(p, current, i.a, i.b, i.line);
    }
    if (i.op != Op::ExportNull && p.slots[i.a].kind == Kind::View) {
        int& binding = state[i.a];
        if (binding == empty) return {"CR001", "view lifetime has ended or was never established", i.line};
        if (i.op == Op::End) {
            binding = empty;
            return {};
        }
        if (binding >= firstParkedTag) {
            if (i.op != Op::ViewResume) return {"CR003", "view permission is parked", i.line};
            return activateView(p, current, static_cast<unsigned>(binding - firstParkedTag), i.a, i.line);
        }
        if (i.op == Op::ViewPark) {
            const int target = binding > 0 ? binding : -binding;
            binding = parkedTag(static_cast<unsigned>(target - 2));
            return {};
        }
        const unsigned owner = static_cast<unsigned>((binding > 0 ? binding : -binding) - 2);
        auto& prefix = current.prefixes[owner];
        if (i.op == Op::InitBytes || (prefix && (i.op == Op::Read || i.op == Op::Write))) {
            const auto& range = viewRange(p, i.a);
            // Activation established representability and bounds. Active views pin the extent.
            const auto end = range.offset + range.length;
            if (i.op == Op::Read && prefix && containsBytes(*prefix, range.offset, range.length)) return {};
            if (i.op == Op::InitBytes && binding < 0 && prefix && range.offset <= *prefix) {
                *prefix = std::max(*prefix, end);
                return {};
            }
            return {"CR008", "byte access requires initialized coverage or a contiguous exclusive initializing write", i.line};
        }
        if (i.op == Op::Read || (i.op == Op::Write && binding < 0)) return {};
        return {"CR003", "view access conflicts with permission", i.line};
    }
    if (i.op == Op::ExtentSet) {
        if (p.aggregate) {
            const auto root = p.aggregate->root;
            if (vacant(state[root]) || borrowed(state, root))
                return {"CR003", "metadata assignment requires exclusive live root", i.line};
        }
        int effect = extentValue(p, current, i.a);
        if (effect == unknownExtent) return {"CR001", "uninitialized extent operand", i.line};
        current.extents[i.b] = effect;
        return {};
    }
    if (i.op == Op::ExportNull) return {};
    if (i.op == Op::ExportRecord) {
        // The successful exit of an exported-record construction: the record and its
        // owned child leave together, satisfying every declared exit premise. The
        // projection to the first member creates and drops no ownership.
        const auto& e = *p.exitRecord;
        const auto& layout = *p.integerRecord;
        const auto root = current.allocations.find(e.root);
        if (vacant(state[e.root]) || root == current.allocations.end())
            return {"CR007", "export requires the live record", i.line};
        if (borrowed(state, e.root)) return {"CR003", "export of a borrowed record", i.line};
        if (state[e.root] != allocatorTag(e.instance) || root->second.allocator != e.instance)
            return {"CR006", "exported record was not captured from the premised instance", i.line};
        if (root->second.token || root->second.extent != layout.bytes)
            return {"CR008", "exported record extent differs from its type", i.line};
        if (!root->second.alignment || *root->second.alignment % e.alignment)
            return {"CR008", "exported record lacks the premised alignment", i.line};
        const auto inc = root->second.incarnation;
        if (e.descriptor) {
            const auto cell = root->second.descriptors.find(e.descriptor->first);
            if (cell == root->second.descriptors.end() || cell->second != e.descriptor->second)
                return {"CR006", "exported descriptor member does not reference the premised storage", i.line};
            if (designated(current, e.descriptor->second) != std::optional<unsigned>(e.instance))
                return {"CR006", "exported descriptor storage no longer designates the instance", i.line};
        }
        if (e.child) {
            const auto [slot, cap] = *e.child;
            const auto child = current.allocations.find(slot);
            const auto& field = p.ownedFields.at(slot);
            if (vacant(state[slot]) || child == current.allocations.end())
                return {"CR007", "export requires the live owned child", i.line};
            if (borrowed(state, slot)) return {"CR003", "export of a borrowed child", i.line};
            if (state[slot] != allocatorTag(e.instance) || child->second.allocator != e.instance)
                return {"CR006", "exported child was not captured from the premised instance", i.line};
            if (child->second.installed != std::make_tuple(inc, field.first, field.second))
                return {"CR008", "exported child is not installed in the record", i.line};
            if (child->second.related != std::make_optional(std::make_pair(inc, cap)))
                return {"CR008", "exported child's extent is not related to its extent member", i.line};
            const int key = current.extents[slot];
            const auto bytes = literalBytes(p, key);
            const auto range = current.ranges.find(static_cast<unsigned>(key));
            if (!(bytes && *bytes > 0) && !(range != current.ranges.end() && range->second.first > 0))
                return {"CR008", "exported child extent is not positive", i.line};
            state[slot] = empty;
            current.extents[slot] = unknownExtent;
            current.allocations.erase(slot);
        }
        state[e.root] = empty;
        current.extents[e.root] = unknownExtent;
        current.allocations.erase(e.root);
        return {};
    }
    auto error = [&](const char* code, const char* why) {
        return Result{code, p.slots[i.a].name + " " + why, i.line};
    };
    if (p.aggregate) {
        const auto& tree = *p.aggregate;
        auto access = fieldAccess(tree, state, i.a, i.line);
        if (!access.code.empty()) {
            if (i.op != Op::DestroyWith || !current.call) return access;
            const auto &call = p.blocks[current.call->block].instructions[current.call->instruction];
            const auto &formal = p.localEntries.at(call.a).consumedChild;
            if (!formal || current.call->places.at(formal->operandSlot) != i.a ||
                formal->allocatorSlot != i.b) return access;
            const auto parent = current.allocations.find(tree.root);
            const auto child = current.allocations.find(i.a);
            const auto loan = std::get<unsigned>(call.arguments[formal->receiverOrdinal]);
            if (state[loan] != -static_cast<int>(tree.root)-2 || conflictingWriterAccess(state,tree.root,loan) ||
                parent == current.allocations.end() || child == current.allocations.end() ||
                child->second.installed != std::make_tuple(parent->second.incarnation,formal->record,formal->member))
                return access;
        }
        if (i.op == Op::Move) {
            if (i.a == tree.root && isField(tree, i.b))
                return error("CR003", "cannot become its own owned field");
            access = fieldAccess(tree, state, i.b, i.line);
            if (!access.code.empty()) return access;
        }
        if (i.op == Op::ExportAggregate) {
            const int family = tree.allocator ? allocatorTag(*tree.allocator) : owning;
            auto checked = [&](unsigned slot) -> Result {
                if (vacant(state[slot])) return {"CR007", "incomplete owned result", i.line};
                if (state[slot] != family) return {"CR006", "incompatible owned result allocator", i.line};
                if (borrowed(state, slot)) return {"CR003", "export of borrowed result", i.line};
                return {};
            };
            auto root = checked(tree.root);
            if (!root.code.empty()) return root;
            for (auto field : tree.fields) {
                auto child = checked(field);
                if (!child.code.empty()) return child;
            }
            for (const auto& b : p.blocks) {
                if (!b.allocationField) continue;
                const auto& f = *b.allocationField;
                const auto receiver = current.allocations.find(f.receiver);
                const auto child = current.allocations.find(b.slot);
                if (receiver == current.allocations.end() || child == current.allocations.end() ||
                    child->second.installed != std::make_tuple(receiver->second.incarnation,f.record,f.member))
                    return error("CR008","export lacks a current installed child");
            }
            for (const auto& r : tree.extents)
                if (current.extents[r.field] == unknownExtent || current.extents[r.field] != current.extents[r.metadata])
                    return error("CR008", "allocation extent and metadata disagree at invariant close");
            for (const auto& claim : p.initializedThrough) {
                const auto length = literalBytes(p, current.extents[claim.metadata]);
                const auto prefix = current.prefixes[claim.owner];
                if (!length || !prefix || *length > *prefix)
                    return error("CR008", "scalar exceeds the established initialized prefix");
            }
            for (const auto& claim : p.metadataResults)
                if (current.extents[claim.slot] != static_cast<int>(claim.symbol))
                    return error("CR008", "independent metadata result obligation failed");
            for (const auto& claim : p.prefixes) {
                const auto prefix = current.prefixes[claim.owner];
                if (!prefix || *prefix < claim.bytes || current.extents[claim.owner] != static_cast<int>(claim.symbol))
                    return error("CR008", "result extent or initialized-prefix obligation failed");
            }
            for (auto field : tree.fields) {
                current.allocations.erase(field);
                current.prefixes[field].reset();
                retireViews(state, field);
                state[field] = empty;
                current.extents[field] = unknownExtent;
            }
            retireViews(state, tree.root);
            state[tree.root] = empty;
            current.extents[tree.root] = unknownExtent;
            current.allocations.erase(tree.root);
            current.prefixes[tree.root].reset();
            return {};
        }
        if (i.a == tree.root && (i.op == Op::Move || i.op == Op::Destroy || i.op == Op::DestroyWith ||
                                 i.op == Op::Shared || i.op == Op::Exclusive)) {
            const bool lending = i.op == Op::Shared || i.op == Op::Exclusive;
            for (auto field : tree.fields) {
                if (vacant(state[field])) continue;
                if (!lending || !current.prefixes[i.a].has_value())
                    return error("CR003", "has an outstanding owned field");
                if (borrowed(state, field))
                    return error("CR003", "has a child with an active permission");
            }
            if (!lending)
                for (auto field : tree.fields) state[field] = empty;
        }
    }
    int& binding = state[i.a];
    // Metadata belongs to the allocation occupying the root. Replacing that
    // place with another allocation must not import stale initialization facts.
    if (p.aggregate && p.aggregate->mode == PackageMode::Construct &&
        ((i.a == p.aggregate->root &&
          (i.op == Op::Move || i.op == Op::Destroy || i.op == Op::DestroyWith)) ||
         (i.op == Op::Move && i.b == p.aggregate->root))) {
        for (const auto& relation : p.aggregate->extents)
            current.extents[relation.metadata] = unknownExtent;
        for (const auto& claim : p.metadataResults)
            current.extents[claim.slot] = unknownExtent;
        for (const auto& claim : p.initializedThrough)
            current.extents[claim.metadata] = unknownExtent;
    }
    if (i.op == Op::SetNull) {
        if (!vacant(binding) || borrowed(state, i.a))
            return error("CR002", "null assignment requires a vacant owner slot");
        binding = knownNull;
        return {};
    }
    if (i.op == Op::Alloc) {
        if (!vacant(binding)) return error("CR002", "would lose existing ownership");
        binding = owning;
        return {};
    }
    if (binding == knownNull) return error("CR005", "is null on this path");
    if (!binding) return error("CR001", "has no live permission on this path");
    if (i.op == Op::End) {
        if (borrowed(state, i.a)) return error("CR003", "has an outstanding derived loan");
        binding = empty;
        return {};
    }
    if (p.slots[i.a].kind == Kind::Region) {
        // Parent links occupy a disjoint range from signed loan targets.
        const auto parent = [](unsigned slot) { return static_cast<int>(maxSlots + 2 + slot); };
        if (binary(i.op) && !vacant(state[i.b]))
            return error("CR002", "requires an empty destination");
        if (i.op == Op::RegionAlloc) {
            state[i.b] = parent(i.a);
            return {};
        }
        for (unsigned child = 0; child < state.size(); ++child) {
            if (state[child] != parent(i.a)) continue;
            if (i.op == Op::Move) {
                state[child] = parent(i.b);
                continue;
            }
            const int target = static_cast<int>(child) + 2;
            if (std::find(state.begin(), state.end(), target) != state.end() ||
                std::find(state.begin(), state.end(), -target) != state.end())
                return error("CR003", "has a child with an outstanding loan");
            state[child] = empty;
        }
        if (i.op == Op::Move) state[i.b] = owning;
        if (i.op != Op::Reset) binding = empty;
        return {};
    }
    if (p.slots[i.a].kind == Kind::Loan) {
        if ((i.op == Op::Write || i.op == Op::Exclusive) && binding > 0)
            return error("CR003", "has only shared permission");
    }
    if (i.op == Op::Read || i.op == Op::Write) {
        unsigned backing = i.a;
        while (p.slots[backing].kind == Kind::Loan) {
            const int parent = state[backing];
            backing = static_cast<unsigned>((parent < 0 ? -parent : parent) - 2);
        }
        if (current.prefixes[backing]) return error("CR008", "requires a bounded byte permission");
    }
    // Encode loan targets separately from the value used for occupied owners.
    const int id = static_cast<int>(i.a) + 2;
    bool shared = std::find(state.begin(), state.end(), id) != state.end();
    bool exclusive = std::find(state.begin(), state.end(), -id) != state.end();
    if (exclusive || (shared && i.op != Op::Read && i.op != Op::Shared))
        return error("CR003", "has a conflicting live loan");
    if (i.op == Op::DestroyWith || i.op == Op::Destroy || i.op == Op::Export || i.op == Op::ExportWith) {
        const bool explicitAllocator = i.op == Op::DestroyWith || i.op == Op::ExportWith;
        const int expected = explicitAllocator ? allocatorTag(i.b) : owning;
        if (binding != expected) {
            const std::string source = binding == owning ? "default destruction contract" :
                "allocator '" + p.slots[static_cast<unsigned>(binding - firstAllocatorTag)].name + "'";
            const std::string supplied = !explicitAllocator ? "default destruction contract" :
                "allocator '" + p.slots[i.b].name + "'";
            return {"CR006", p.slots[i.a].name + " requires " + source + " but operation specifies " + supplied, i.line};
        }
        retireViews(state, i.a);
        current.allocations.erase(i.a);
        binding = empty;
        current.extents[i.a] = unknownExtent;
        current.prefixes[i.a].reset();
        return {};
    }
    if (binary(i.op) && !vacant(state[i.b]))
        return {"CR002", p.slots[i.b].name + " already holds a permission", i.line};
    switch (i.op) {
    case Op::Move:
        std::replace(state.begin(), state.end(), parkedTag(i.a), parkedTag(i.b));
        current.allocations.erase(i.b);
        if (auto allocation = current.allocations.extract(i.a); !allocation.empty()) {
            allocation.key() = i.b;
            allocation.mapped().related.reset(); // A moved child leaves its entry relation.
            current.allocations.insert(std::move(allocation));
        }
        state[i.b] = binding;
        binding = empty;
        current.prefixes[i.b] = current.prefixes[i.a];
        current.prefixes[i.a].reset();
        current.extents[i.b] = current.extents[i.a];
        current.extents[i.a] = unknownExtent;
        break;
    case Op::Shared: state[i.b] = id; break;
    case Op::Exclusive: state[i.b] = -id; break;
    case Op::Read: case Op::Write: break;
    default: return error("CR900", "invalid ownership operation");
    }
    return {};
}
}
// A borrowed-receiver return: the record in its entry lifetime (the entry incarnation),
// from the premised instance with its entry evidence, unlent; its descriptor member
// still referencing the storage that designates the instance; its owned child either
// the entry's child, installed in that lifetime and related to its extent member,
// unlent, or (when the entry admits it) a null member.
Result borrowedReturn(const Program& p, const State& current, const Bindings& state) {
    const auto& e = *p.entryRecord;
    const auto entry = entryState(p);
    const auto& initial = entry.allocations.at(e.root);
    const auto root = current.allocations.find(e.root);
    if (vacant(state[e.root]) || root == current.allocations.end() || root->second.incarnation != initial.incarnation)
        return {"CR007", "borrowed receiver not returned in its entry lifetime"};
    if (borrowed(state, e.root)) return {"CR003", "borrowed receiver returned with an outstanding loan"};
    if (state[e.root] != allocatorTag(e.instance) || root->second.allocator != e.instance ||
        root->second.token || root->second.extent != initial.extent || root->second.alignment != initial.alignment)
        return {"CR006", "borrowed receiver's evidence differs from its entry"};
    if (e.descriptor) {
        const auto cell = root->second.descriptors.find(e.descriptor->first);
        if (cell == root->second.descriptors.end() || cell->second != e.descriptor->second)
            return {"CR006", "borrowed receiver's descriptor member does not reference the premised storage"};
        if (designated(current, e.descriptor->second) != std::optional<unsigned>(e.instance))
            return {"CR006", "borrowed receiver's descriptor storage no longer designates the instance"};
    }
    // M3: a program that resizes its child is judged by the generalized invariant: no replacement
    // pending, and the child by its current lifetime (any incarnation) installed in the entry record
    // lifetime and related to its extent member. Every other program by the legacy one, unchanged.
    const bool replacing = resizesChild(p);
    if (replacing && current.pending)
        return {"CR008", "borrowed receiver returned with a child replacement pending"};
    if (e.child) {
        const auto& c = *e.child;
        if (state[c.slot] == knownNull) {
            if (!c.nullable) return {"CR008", "borrowed receiver's owned child is null, which its entry excludes"};
        } else if (replacing) {
            const auto child = current.allocations.find(c.slot);
            const auto& field = p.ownedFields.at(c.slot);
            if (vacant(state[c.slot]) || child == current.allocations.end())
                return {"CR007", "borrowed receiver's owned child released or replaced without restoring the invariant"};
            if (borrowed(state, c.slot)) return {"CR003", "borrowed receiver's child returned with an outstanding loan"};
            if (state[c.slot] != allocatorTag(e.instance))
                return {"CR006", "borrowed receiver's child is not from the premised instance"};
            if (child->second.installed != std::make_tuple(initial.incarnation, field.first, field.second))
                return {"CR008", "borrowed receiver's child is not installed in the record"};
            if (child->second.related != std::make_optional(std::make_pair(initial.incarnation, c.cap)))
                return {"CR008", "borrowed receiver's child extent is no longer related to its extent member"};
        } else {
            const auto child = current.allocations.find(c.slot);
            const auto& field = p.ownedFields.at(c.slot);
            const auto entryChild = entry.allocations.find(c.slot);
            if (vacant(state[c.slot]) || child == current.allocations.end() || entryChild == entry.allocations.end() ||
                child->second.incarnation != entryChild->second.incarnation)
                return {"CR007", "borrowed receiver's owned child released or replaced without restoring the invariant"};
            if (borrowed(state, c.slot)) return {"CR003", "borrowed receiver's child returned with an outstanding loan"};
            if (state[c.slot] != allocatorTag(e.instance) || child->second.allocator != e.instance)
                return {"CR006", "borrowed receiver's child is not from the premised instance"};
            if (child->second.installed != std::make_tuple(initial.incarnation, field.first, field.second))
                return {"CR008", "borrowed receiver's child is not installed in the record"};
            if (child->second.related != std::make_optional(std::make_pair(initial.incarnation, c.cap)))
                return {"CR008", "borrowed receiver's child extent is no longer related to its extent member"};
        }
    }
    // M4 (Lean exitObligations): the declared exit relations and initialized-prefix bound, over the
    // members' current values, entailed by the path facts at this return.
    if (!e.exitRelations.empty() || e.initialized) {
        const auto ctx = pathContext(p, current);
        if (!ctx) return {"CR008", "declared exit obligations without path facts"};
        const auto& record = root->second;
        const auto symbolRow = [&](unsigned k) {
            const auto bytes = literalBytes(p, static_cast<int>(k));
            return bytes ? rowConst(p, static_cast<__int128>(*bytes)) : rowUnit(p, k);
        };
        const auto memberRow = [&](unsigned m) -> std::optional<Row> {
            if (const auto sym = record.symbols.find(m); sym != record.symbols.end()) return symbolRow(sym->second);
            if (const auto cell = record.cells.find(m); cell != record.cells.end())
                return rowConst(p, static_cast<__int128>(cell->second));
            return std::nullopt;
        };
        const auto entails = [&](const std::vector<Row>& c, const std::optional<Row>& goal) {
            return goal && pathEntails(c, *goal);
        };
        for (const auto& r : e.exitRelations) {
            const auto ra = memberRow(r.a), rb = memberRow(r.b);
            const auto goal = ra && rb ? rowSub(*ra, *rb) : std::nullopt;
            bool holds;
            if (!r.ifPositive) holds = entails(*ctx, goal);
            else {
                const auto rx = memberRow(*r.ifPositive);
                if (!rx) holds = false;
                else {
                    // Lean exitRelationHolds: `x ≥ 1` joins the path facts, and the context (with
                    // conditional entry relations activated under it) is rebuilt.
                    const auto positive = rowSub(rowConst(p, 1), *rx);
                    std::optional<std::vector<Row>> extended;
                    if (positive) {
                        State assumed = current;
                        assumed.facts.insert(assumed.facts.begin(), *positive);
                        extended = pathContext(p, assumed);
                    }
                    holds = pathEntails(*ctx, *rx) || (extended && entails(*extended, goal));
                }
            }
            if (!holds) return {"CR008", "declared exit relation not established over the members' current values"};
        }
        if (e.initialized) {
            const auto rl = memberRow(*e.initialized);
            bool holds = false;
            if (rl && e.child) {
                const auto& c = *e.child;
                if (state[c.slot] == knownNull) holds = pathEntails(*ctx, *rl);
                else if (const auto child = current.allocations.find(c.slot);
                         child != current.allocations.end() && child->second.prefixBounds &&
                         !child->second.prefixBounds->empty()) {  // an empty list is no evidence
                    std::vector<unsigned> bounds = *child->second.prefixBounds;
                    if (child->second.captured) bounds.push_back(*child->second.captured);
                    holds = std::all_of(bounds.begin(), bounds.end(), [&](unsigned k) {
                        return entails(*ctx, rowSub(*rl, symbolRow(k))); });
                }
            }
            if (!holds) return {"CR008", "declared initialized prefix not established at return"};
        }
    }
    return {};
}

Result checkInstructionForms(const Program& p) {
    const bool localStorage = p.aggregate && !p.aggregate->mode;
    // A consumed-record provider: the consume-mode shape composed with a typed
    // record and premised entry inventory (entry_record), in the instance profile.
    const bool entryComposition = p.entryRecord && p.aggregate && p.aggregate->mode == PackageMode::Consume;
    if (p.entryRecord && !entryComposition) return {"CR900","entry record outside a consumed record shape"};
    // Owned record fields (D3c): local storage (or a consumed record) composed with a typed
    // record inside the allocator-instance profile. The children are exactly the declared
    // owned fields, each bound to one `own` member, so an owned member is never also a cell.
    const bool exportComposition = p.exitRecord && p.aggregate && p.aggregate->mode == PackageMode::Construct;
    if (p.exitRecord && !exportComposition) return {"CR900","exit record outside an exported-record construction"};
    if (p.pointerResult != exportComposition) return {"CR900","pointer result outside an exported-record construction"};
    const bool ownedComposition = (localStorage || entryComposition || exportComposition) && p.integerRecord && !p.allocatorInstances.empty();
    if (entryComposition) {
        const auto& e = *p.entryRecord;
        const auto& g = *p.aggregate;
        const auto slotKind = [&](unsigned s, Kind k) { return s < p.slots.size() && p.slots[s].kind == k; };
        const auto literal = std::find_if(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) {
            return l.symbol == e.key; });
        if (!ownedComposition || !p.integerRecord->typed || e.root != g.root || !g.allocator || *g.allocator != e.instance ||
            !slotKind(e.root,Kind::Owner) || !slotKind(e.instance,Kind::Allocator) || !p.allocatorInstances.count(e.instance) ||
            !slotKind(e.key,Kind::Symbol) || literal == p.literals.end() || literal->bytes != p.integerRecord->bytes ||
            !e.alignment || e.alignment % p.integerRecord->alignment || (e.alignment & (e.alignment - 1)) ||
            !g.extents.empty() || !p.allocatorAlignments.empty())
            return {"CR900","invalid consumed-record entry premise"};
        // E4: the descriptor member references the premised instance's own storage.
        if (e.descriptor && (e.descriptor->first >= p.integerRecord->members.size() ||
            p.integerRecord->members[e.descriptor->first].type != "desc" || e.descriptor->second != e.instance))
            return {"CR900","invalid entry descriptor member"};
        // E5/E6: the child is a declared owned field; its extent member is an unsigned size_t-width integer.
        if (e.child) {
            const auto& c = *e.child;
            const auto cap = c.cap < p.integerRecord->members.size() ? &p.integerRecord->members[c.cap] : nullptr;
            if (!p.ownedFields.count(c.slot) || !cap || cap->bits != p.sizeBits ||
                (cap->type != "uint" && cap->type != "ulong" && cap->type != "ullong"))
                return {"CR900","invalid entry child premise"};
        }
        if (g.fields.size() != (e.child ? 1u : 0u) || (e.child && g.fields.front() != e.child->slot))
            return {"CR900","entry children differ from the premised child"};
        // Symbolic scalar entry values (M2b): each an unsigned size_t-width member holding its own
        // fresh symbol (a symbol slot that is no literal, token or record key); relations name
        // declared scalars only, two distinct ones, without repetition.
        const auto& members = p.integerRecord->members;
        const auto sizeMember = [&](unsigned m) {
            return m < members.size() && members[m].bits == p.sizeBits &&
                   (members[m].type == "uint" || members[m].type == "ulong" || members[m].type == "ullong"); };
        std::set<unsigned> scalarMembers;
        for (const auto& sc : e.scalars) {
            const bool literalSymbol = std::any_of(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) {
                return l.symbol == sc.symbol; });
            if (!sizeMember(sc.member) || !slotKind(sc.symbol,Kind::Symbol) || sc.symbol == e.key || literalSymbol ||
                p.tokens.count(sc.symbol))
                return {"CR900","invalid entry scalar"};
            scalarMembers.insert(sc.member);
        }
        std::set<std::tuple<unsigned,unsigned,long>> seenRelations;
        for (const auto& r : e.relations)
            if (!scalarMembers.count(r.a) || !scalarMembers.count(r.b) || r.a == r.b ||
                (r.ifPositive && !scalarMembers.count(*r.ifPositive)) ||
                !seenRelations.emplace(r.a, r.b, r.ifPositive ? static_cast<long>(*r.ifPositive) : -1L).second)
                return {"CR900","invalid entry relation"};
        // M4 (Lean entryComposes): exit relations over declared scalars without repetition, with path
        // facts; the initialized-prefix member a declared scalar with a child; R5 only with a resize.
        std::set<std::tuple<unsigned,unsigned,long>> seenExit;
        for (const auto& r : e.exitRelations)
            if (!scalarMembers.count(r.a) || !scalarMembers.count(r.b) || r.a == r.b || !p.factsSlot ||
                (r.ifPositive && !scalarMembers.count(*r.ifPositive)) ||
                !seenExit.emplace(r.a, r.b, r.ifPositive ? static_cast<long>(*r.ifPositive) : -1L).second)
                return {"CR900","invalid exit relation"};
        if (e.initialized && (!scalarMembers.count(*e.initialized) || !e.child || !p.factsSlot))
            return {"CR900","invalid initialized-prefix premise"};
        if (e.prefixPreserved && !resizesChild(p))
            return {"CR900","prefix preservation without a child resize"};
        // M5 (Lean entryComposes): each declared source region's length is a `size` formal bound to a local.
        for (const auto& region : p.sourceRegions)
            if (std::none_of(p.inputValues.begin(), p.inputValues.end(),
                             [&](const auto& v) { return v[0] == region.second; }))
                return {"CR900","source region length without a bound size formal"};
        // Value loads and stores of a record provider (M2b): through the record root, into or from a
        // scalar local, at an unsigned size_t-width member; only with declared entry scalars.
        for (const auto& b : p.blocks)
            for (const auto& i : b.instructions)
                if (i.op == Op::LoadValue || i.op == Op::StoreValue) {
                    const auto& f = *i.projection;
                    if (e.scalars.empty() || f.record != p.integerRecord->record || !sizeMember(f.member) ||
                        f.bitOffset != std::uint64_t(members[f.member].offset) * 8 || !slotKind(i.b,Kind::Extent) ||
                        (i.op == Op::StoreValue && i.a != e.root) ||
                        (i.op == Op::LoadValue && !slotKind(static_cast<unsigned>(*i.literal),Kind::Symbol)))
                        return {"CR900", std::string("invalid ") + name(i.op) + " operands", i.line};
                }
        for (const auto& b : p.blocks)
            if (b.guard != Guard::None && b.guard != Guard::Present && !(b.guard == Guard::Compare && p.factsSlot) &&
                !(b.guard == Guard::ResizeChild && p.factsSlot && p.receiver == ReceiverMode::Exclusive) &&
                !(b.guard == Guard::Dispatch && p.factsSlot && b.dispatch && b.dispatch->recv == e.root))
                return {"CR900","consumed-record provider admits no acquisition",b.line};
        // Path arithmetic (M2c): one facts slot; each declared `size` formal bound once to a scalar
        // local and a fresh symbol; each checked result a symbol slot of its own with scalar operands;
        // comparisons only with path facts (Lean entryComposes).
        {
            const auto symbolFree = [&](unsigned k) {
                const bool literalSymbol = std::any_of(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) {
                    return l.symbol == k; });
                return slotKind(k,Kind::Symbol) && k != e.key && !literalSymbol && !p.tokens.count(k) &&
                       std::none_of(e.scalars.begin(), e.scalars.end(), [&](const EntryScalar& sc) { return sc.symbol == k; });
            };
            const auto operandOk = [&](bool slot, std::uint64_t v) {
                return slot ? v < p.slots.size() && slotKind(static_cast<unsigned>(v),Kind::Extent)
                            : (p.sizeBits >= 64 || v < (std::uint64_t{1} << p.sizeBits));
            };
            if (p.factsSlot && !slotKind(*p.factsSlot,Kind::Facts)) return {"CR900","invalid path facts slot"};
            if (!p.inputValues.empty() && !p.factsSlot) return {"CR900","provider input values without path facts"};
            std::set<unsigned> inputSymbols, results;
            for (const auto& [ordinal, local, symbol] : p.inputValues)
                if (!slotKind(local,Kind::Extent) || !symbolFree(symbol) || !inputSymbols.insert(symbol).second)
                    return {"CR900","invalid provider input value"};
            for (const auto& b : p.blocks) {
                if (b.guard == Guard::Compare &&
                    (!p.factsSlot || !operandOk(b.compare->left.slot, b.compare->left.value) ||
                     !operandOk(b.compare->right.slot, b.compare->right.value)))
                    return {"CR900","invalid provider comparison",b.line};
                for (const auto& i : b.instructions)
                    if (i.op == Op::ValueArith &&
                        (!p.factsSlot || !slotKind(i.a,Kind::Extent) || !symbolFree(i.b) || inputSymbols.count(i.b) ||
                         !operandOk(i.arith->first.first, i.arith->first.second) ||
                         !operandOk(i.arith->second.first, i.arith->second.second) || !results.insert(i.b).second))
                        return {"CR900","invalid checked arithmetic operands",i.line};
                    else if (i.op == Op::ValueScale &&
                        (!p.factsSlot || !slotKind(i.a,Kind::Extent) || !symbolFree(i.b) || inputSymbols.count(i.b) ||
                         !operandOk(i.arith->first.first, i.arith->first.second) || i.arith->second.first ||
                         i.arith->second.second == 0 || static_cast<__int128>(i.arith->second.second) > sizeMax(p) ||
                         !results.insert(i.b).second))
                        return {"CR900","invalid checked scaling operands",i.line};
                    else if (i.op == Op::ValueSet &&
                        (!p.factsSlot || !slotKind(i.a,Kind::Extent) || !slotKind(i.b,Kind::Extent) || i.a == i.b))
                        return {"CR900","invalid scalar assignment operands",i.line};
            }
        }
        // A borrowed receiver is declared exactly with the `aggregate_borrow` shape. A shared
        // receiver admits loans, loads and pointer tests only: no write, release, move or
        // descriptor write is within a shared borrow.
        if (p.borrowShape != p.receiver.has_value())
            return {"CR900","borrowed-receiver shape and receiver mode differ"};
        if (p.receiver == ReceiverMode::Shared)
            for (const auto& b : p.blocks)
                for (const auto& i : b.instructions)
                    if (i.op != Op::Shared && i.op != Op::End && i.op != Op::LoadMember && i.op != Op::TestPointer &&
                        i.op != Op::LoadDescriptor && i.op != Op::DefineInt && i.op != Op::LoadValue &&
                        i.op != Op::ValueArith && i.op != Op::ValueScale && i.op != Op::ValueSet)
                        return {"CR900","operation outside a shared receiver's permission",i.line};
        // An exclusive receiver's authority, also an operation list (never justified by the
        // exit check alone): loans, loads, scalar literals and integer member stores; and over
        // the owned child only release through its member, followed by nulling the member, and
        // only when the entry admits a null child. The lent record itself is never released,
        // moved, exported or re-pointed (no descriptor or pointer store).
        if (p.receiver == ReceiverMode::Exclusive) {
            const auto& child = p.entryRecord->child;
            for (const auto& b : p.blocks)
                for (const auto& i : b.instructions) {
                    const bool general = i.op == Op::Shared || i.op == Op::Exclusive || i.op == Op::End ||
                        i.op == Op::LoadMember || i.op == Op::TestPointer || i.op == Op::LoadDescriptor ||
                        i.op == Op::DefineInt || i.op == Op::StoreMember || i.op == Op::LoadValue ||
                        i.op == Op::StoreValue || i.op == Op::ValueArith || i.op == Op::ValueScale ||
                        i.op == Op::ValueSet;
                    const bool childNull = i.op == Op::SetNull && child && i.a == child->slot;
                    const bool childRelease = i.op == Op::ReleaseSized && i.projection && child && child->nullable &&
                        i.a == child->slot;
                    // M3: installing a child resize's replacement (from its temporary) into the child member.
                    const bool install = installsReplacement(p, i);
                    // M5: a copy into the premised child from a byte source with all three premises.
                    const unsigned src = i.literal ? static_cast<unsigned>(*i.literal) : 0;
                    const bool copy = i.op == Op::CopyBytes && child && i.a == child->slot && p.factsSlot &&
                        p.sourceRegions.count(src) && p.sourceDisjoint.count(src) && p.sourceUnshared.count(src);
                    if (!general && !childNull && !childRelease && !install && !copy)
                        return {"CR900","operation outside an exclusive receiver's authority",i.line};
                }
        }
    } else if (p.borrowShape || p.receiver) {
        return {"CR900","borrowed receiver outside a record provider"};
    }
    const auto unsignedSize = [&](const RecordMember& m) {
        return m.bits == p.sizeBits && (m.type == "uint" || m.type == "ulong" || m.type == "ullong"); };
    if (exportComposition) {
        // Exported-record construction (factory route): one typed record from a declared
        // instance, its owned child, scalar locals over extent literals and input
        // tokens, and a successful exit that establishes the consumer's entry premises.
        const auto& e = *p.exitRecord;
        const auto& g = *p.aggregate;
        const auto slotKind = [&](unsigned s, Kind k) { return s < p.slots.size() && p.slots[s].kind == k; };
        const auto literal = std::find_if(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) {
            return l.symbol == e.key; });
        if (!ownedComposition || !p.integerRecord->typed || e.root != g.root || !g.allocator || *g.allocator != e.instance ||
            !slotKind(e.root,Kind::Owner) || !slotKind(e.instance,Kind::Allocator) || !p.allocatorInstances.count(e.instance) ||
            !slotKind(e.key,Kind::Symbol) || literal == p.literals.end() || literal->bytes != p.integerRecord->bytes ||
            e.alignment % p.integerRecord->alignment || (e.alignment & (e.alignment - 1)) || !g.extents.empty() ||
            p.entryRecord || p.voidResult)
            return {"CR900","invalid exported-record premise"};
        const auto& layout = *p.integerRecord;
        if (e.descriptor && (e.descriptor->first >= layout.members.size() ||
            layout.members[e.descriptor->first].type != "desc" || e.descriptor->second != e.instance))
            return {"CR900","invalid exported descriptor member"};
        if (e.child) {
            const auto [child, cap] = *e.child;
            const auto declared = p.ownedExtents.find(child);
            if (!p.ownedFields.count(child) || cap >= layout.members.size() || !unsignedSize(layout.members[cap]) ||
                declared == p.ownedExtents.end() || declared->second != std::make_pair(layout.record,cap))
                return {"CR900","invalid exported child premise"};
        }
        if (g.fields.size() != (e.child ? 1u : 0u) || (e.child && g.fields.front() != e.child->first))
            return {"CR900","exported children differ from the premised child"};
        for (const auto& [child, extent] : p.ownedExtents)
            if (!p.ownedFields.count(child) || extent.first != layout.record || extent.second >= layout.members.size() ||
                !unsignedSize(layout.members[extent.second]))
                return {"CR900","invalid owned extent member"};
        std::map<unsigned,unsigned> produced;
        for (const auto& entry : p.tokens) {
            const unsigned token = entry.first;
            if (!slotKind(token,Kind::Symbol) || entry.second != p.sizeBits ||
                std::any_of(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) { return l.symbol == token; }))
                return {"CR900","invalid input token"};
        }
        const auto value = [&](unsigned s) { return slotKind(s,Kind::Extent); };
        const auto literalSymbol = [&](unsigned s) {
            return slotKind(s,Kind::Symbol) && !p.tokens.count(s) &&
                std::any_of(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) { return l.symbol == s; }); };
        const auto limit = p.sizeBits == 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1;
        for (size_t pc = 0; pc < p.blocks.size(); ++pc) {
            const auto& b = p.blocks[pc];
            for (auto target : b.successors)
                if (target <= pc) return {"CR902","exported-record construction requires forward control flow",b.line};
            if (b.guard == Guard::Query && (!slotKind(b.slot,Kind::Allocator) || !p.allocatorInstances.count(b.slot)))
                return {"CR900","query of a non-descriptor operand",b.line};
            if (b.guard == Guard::Compare)
                for (const auto* o : {&b.compare->left, &b.compare->right})
                    if ((o->slot && (o->value >= p.slots.size() || !value(static_cast<unsigned>(o->value)))) ||
                        (!o->slot && o->value > limit))
                        return {"CR900","invalid comparison operand",b.line};
            for (const auto& i : b.instructions) {
                const bool ok =
                    i.op == Op::ValueInput ? value(i.a) && p.tokens.count(i.b) && ++produced[i.b] == 1 :
                    i.op == Op::ValueSet ? value(i.a) && i.a != i.b && (value(i.b) || literalSymbol(i.b)) :
                    i.op == Op::StoreValue ? i.a == g.root && value(i.b) && i.projection->record == layout.record &&
                        i.projection->member < layout.members.size() && unsignedSize(layout.members[i.projection->member]) &&
                        i.projection->bitOffset == std::uint64_t(layout.members[i.projection->member].offset) * 8 :
                    i.op == Op::StoreFunction ? i.a == g.root && p.designators.count(static_cast<std::uint64_t>(*i.literal)) &&
                        i.projection->record == layout.record &&
                        i.projection->member < layout.members.size() && layout.members[i.projection->member].type == "fn" &&
                        i.projection->bitOffset == std::uint64_t(layout.members[i.projection->member].offset) * 8 :
                    true;
                if (!ok) return {"CR900", std::string("invalid ") + name(i.op) + " operands", i.line};
            }
        }
    } else if (!p.tokens.empty() || !p.ownedExtents.empty() || !p.designators.empty() || std::any_of(p.blocks.begin(),p.blocks.end(),[&p](const Block& b) {
            return b.guard == Guard::Query || (b.guard == Guard::Compare && !p.factsSlot) ||
                std::any_of(b.instructions.begin(),b.instructions.end(),[&p](const Instruction& i) {
                    return i.op == Op::ValueInput || (i.op == Op::ValueSet && !p.factsSlot) || i.op == Op::StoreFunction ||
                           i.op == Op::ExportRecord; }); }))
        return {"CR900","scalar locals, inputs, function members and record export require an exported-record construction"};
    if (p.voidResult && !entryComposition) return {"CR900","void result outside a consumed-record provider"};
    if (!p.providerInputs.empty() && !entryComposition) return {"CR900","provider formals outside a record provider"};
    // A record provider with an int result (M2a) returns integer literals only.
    if (entryComposition && !p.voidResult)
        for (const auto& b : p.blocks) {
            if (std::holds_alternative<DefinitionSite>(b.scalarReturn))
                return {"CR900","record provider result other than an integer literal",b.line};
            const auto* v = std::get_if<std::int64_t>(&b.scalarReturn);
            if (v && p.scalarSignatureBits < 64 &&
                (*v < -(std::int64_t{1} << (p.scalarSignatureBits - 1)) ||
                 *v >= (std::int64_t{1} << (p.scalarSignatureBits - 1))))
                return {"CR900","record provider result outside its int type",b.line};
        }
    for (const auto& b : p.blocks)
        if (p.voidResult && b.scalarReturn.index() != 0) return {"CR900","scalar result from a void provider",b.line};
    if (ownedComposition) {
        const auto& g = *p.aggregate;
        const auto& layout = *p.integerRecord;
        std::set<unsigned> declared;
        for (const auto& [slot, field] : p.ownedFields) {
            declared.insert(slot);
            if (field.first != layout.record || field.second >= layout.members.size() ||
                layout.members[field.second].type != "own")
                return {"CR900","owned field outside the record's owned members"};
        }
        if (declared != std::set<unsigned>(g.fields.begin(),g.fields.end()) || declared.count(g.root))
            return {"CR900","owned fields differ from the record's children"};
        for (const auto& b : p.blocks)
            if (b.guard == Guard::TryAllocSized && isField(g,b.slot) && !b.allocationField)
                return {"CR900","missing owned-field allocation destination",b.line};
    } else if (!p.ownedFields.empty()) return {"CR900","owned field outside a typed local record"};
    if (localStorage) {
        const auto& g = *p.aggregate;
        std::set<unsigned> owners{g.root};
        const auto owner = [&](unsigned s) { return s < p.slots.size() && p.slots[s].kind == Kind::Owner; };
        if (!owner(g.root) || g.fields.empty() || !g.extents.empty() || p.firstMember || p.scalars ||
            !p.prefixes.empty() || !p.metadataResults.empty() || !p.initializedThrough.empty() ||
            !p.resizeSizes.empty() || !p.interfaceLayout.empty() || (p.integerRecord && !ownedComposition) || p.sharedInput ||
            (g.allocator && (*g.allocator >= p.slots.size() || p.slots[*g.allocator].kind != Kind::Allocator)) ||
            std::any_of(g.fields.begin(),g.fields.end(),[&](unsigned s){return !owner(s) || !owners.insert(s).second;}))
            return {"CR900","invalid local aggregate storage"};
        for (const auto& b : p.blocks)
            for (const auto& i : b.instructions)
                if (exports(i.op)) return {"CR900","resource escape requires a declared transfer",i.line};
    }
    const bool projected = std::any_of(p.blocks.begin(),p.blocks.end(),
        [](const Block& b) { return b.allocationField.has_value(); });
    if (projected) {
        if (!p.aggregate || (!localStorage && p.aggregate->mode != PackageMode::Construct) || p.scalars ||
            (!localStorage && !exportComposition && p.scalarSignatureBits) || p.sharedInput ||
            std::any_of(p.localEntries.begin(),p.localEntries.end(),[&](const auto& e){
                return !localStorage || !e.first || !e.second.consumedChild;
            }))
            return {"CR902","projected acquisition requires a closed aggregate construction"};
        std::map<unsigned,std::pair<unsigned,unsigned>> declarations;
        std::map<std::pair<unsigned,unsigned>,unsigned> slots;
        for (size_t pc = 0; pc < p.blocks.size(); ++pc) {
            const auto& b = p.blocks[pc];
            for (auto target : b.successors)
                if (target <= pc) return {"CR902","projected acquisition requires forward control flow"};
            if (b.guard == Guard::TryAlloc || b.guard == Guard::TryAllocWith ||
                b.guard == Guard::Replace || b.guard == Guard::Resize)
                return {"CR902","projected allocation requires sized acquisitions without replacement",b.line};
            for (const auto& i : b.instructions) {
                if (ownedComposition) break; // The instance profile governs its instructions.
                if (i.op != Op::DestroyWith && i.op != Op::Shared && i.op != Op::Exclusive &&
                    i.op != Op::End && !(localStorage && (i.op == Op::DefineInt || i.op == Op::StoreRoot || i.op == Op::LoadRoot || i.op == Op::NotEqualInt || i.op == Op::CallLocal)) && i.op != Op::ExportAggregate && i.op != Op::ExportNull)
                    return {"CR902","instruction outside projected ownership profile",i.line};
            }
            if (b.guard == Guard::TryAllocSized && isField(*p.aggregate,b.slot) && !b.allocationField)
                return {"CR900","missing owned-field allocation destination",b.line};
            if (!b.allocationField) continue;
            const auto& f = *b.allocationField;
            if (b.guard != Guard::TryAllocSized || f.receiver != p.aggregate->root ||
                f.receiver == b.slot || !isField(*p.aggregate,b.slot))
                return {"CR900","invalid owned-field allocation destination",b.line};
            const auto identity = std::make_pair(f.record,f.member);
            if (ownedComposition && p.ownedFields.at(b.slot) != identity)
                return {"CR900","owned-field acquisition differs from the declared member",b.line};
            if ((!declarations.empty() && declarations.begin()->second.first != f.record) ||
                declarations.emplace(b.slot,identity).first->second != identity ||
                slots.emplace(identity,b.slot).first->second != b.slot)
                return {"CR900","inconsistent owned-field allocation destinations",b.line};
        }
    }
    auto fits = [](unsigned bits, std::int64_t value) {
        if (bits == 64) return true;
        if (bits != 16 && bits != 32) return false;
        const auto limit = std::int64_t{1} << (bits-1);
        return value >= -limit && value < limit;
    };
    for (const auto& slot : p.slots)
        if (slot.kind < Kind::Owner || slot.kind > Kind::Facts)
            return {"CR900", "unknown slot kind"};
    const unsigned signature = p.sharedInput ? p.sharedInput->resultField.bits : p.scalarSignatureBits;
    if ((p.sharedInput && p.scalarSignatureBits) || (p.scalarSignatureBits && !fits(signature,0)))
        return {"CR900", "invalid function signature"};
    auto producesScalar = [&](const Instruction& instruction) {
        const auto op = instruction.op;
        if (op == Op::CallLocal) {
            auto signature = p.localEntries.find(instruction.a);
            return signature != p.localEntries.end() && !signature->second.returnsVoid;
        }
        return op == Op::ArgumentInt || op == Op::ReadField || op == Op::NotEqualInt || op == Op::DefineInt || op == Op::LoadMember || op == Op::TestPointer || op == Op::LoadRoot; };
    const bool parametric = p.localEntries.count(0);
    for (const auto& entry : p.localEntries) {
        const auto& formals = entry.second.parameters;
        if (!p.scalarSignatureBits || entry.first >= p.blocks.size())
            return {"CR900", "invalid local function entry"};
        const auto& child = entry.second.consumedChild;
        if (child) {
            if ((!parametric && (!projected || !localStorage)) || !entry.second.returnsVoid || formals.size() != 1 ||
                child->receiverOrdinal != 0 || formals[0].use != FormalUse::Exclusive ||
                (parametric && (p.slots.size() != 3 || p.localEntries.size() != 1 || p.aggregate || !p.allocatorAlignments.empty())) ||
                (!parametric && (!p.aggregate->allocator || child->allocatorSlot != *p.aggregate->allocator ||
                    isField(*p.aggregate,child->operandSlot) || p.aggregate->root == child->operandSlot)) || p.integerRecord || child->operandSlot >= p.slots.size() ||
                p.slots[child->operandSlot].kind != Kind::Owner || child->allocatorSlot >= p.slots.size() ||
                p.slots[child->allocatorSlot].kind != Kind::Allocator)
                return {"CR900","invalid projected consumption premise"};
        }
        if (parametric && !child && (!p.allocatorAlignments.empty() || p.slots.size() != 1 || p.localEntries.size() != 1 || !p.integerRecord || formals.size() != 2 ||
                std::count_if(formals.begin(),formals.end(),[](auto f){return f.use == FormalUse::Int;}) != 1 ||
                std::count_if(formals.begin(),formals.end(),[](auto f){return f.use == FormalUse::Exclusive;}) != 1))
            return {"CR900","unsupported incoming provider signature"};
        std::set<unsigned> used;
        for (auto formal : formals) {
            if (formal.use == FormalUse::Int && formal.slot == 0) continue;
            const auto slot = formal.slot;
            if (formal.use <= FormalUse::Int || formal.use > FormalUse::Exclusive ||
                slot >= p.slots.size() || !used.insert(slot).second ||
                (p.slots[slot].kind != Kind::Loan && !(formal.use == FormalUse::Place && p.slots[slot].kind == Kind::Owner)))
                return {"CR900", "invalid local function resource parameter"};
        }
    }
    auto functionAt = [&](unsigned pc) {
        auto after = p.localEntries.upper_bound(pc);
        return after == p.localEntries.begin() ? 0u : std::prev(after)->first;
    };
    const bool sizedInvocation = signature && (p.receiver || std::any_of(p.blocks.begin(), p.blocks.end(), [](const Block& b) {
        return b.guard == Guard::TryAllocSized || b.guard == Guard::Dispatch || std::any_of(b.instructions.begin(), b.instructions.end(),
            [](const Instruction& i) { return i.op == Op::DestroySizedValue || i.op == Op::ReleaseSized; });
    }));
    // Closed invocation over declared allocator descriptors: no aggregate,
    // shared input, local provider or typed scalar graph participates.
    // A configured typed record is compatible with the profile: its alignment
    // evidence may come only from a premise on a declared instance.
    const bool instanceProfile = sizedInvocation && !p.sharedInput && (!p.aggregate || ownedComposition) &&
        p.localEntries.empty() && !p.scalars && p.interfaceLayout.empty() &&
        std::all_of(p.allocatorAlignments.begin(), p.allocatorAlignments.end(), [&](const auto& entry) {
            return p.allocatorInstances.count(entry.first) != 0; });
    const bool descriptorOps = std::any_of(p.blocks.begin(), p.blocks.end(), [](const Block& b) {
        return std::any_of(b.instructions.begin(), b.instructions.end(), [](const Instruction& i) {
            return i.op == Op::AllocatorCopy || i.op == Op::AllocatorRequire || i.op == Op::AllocatorInvalidate || i.op == Op::ReleaseSized; }); });
    // Inside the profile every release resolves its descriptor; the legacy
    // forms that name an allocator directly are refused.
    if (!p.allocatorInstances.empty() && std::any_of(p.blocks.begin(), p.blocks.end(), [](const Block& b) {
            return std::any_of(b.instructions.begin(), b.instructions.end(), [](const Instruction& i) {
                return i.op == Op::DestroySizedValue || i.op == Op::DestroyWith || i.op == Op::Destroy; }); }))
        return {"CR900", "undesignated release inside the allocator instance profile"};
    if ((descriptorOps || !p.allocatorInstances.empty()) && (!instanceProfile || p.allocatorInstances.empty() ||
            std::any_of(p.allocatorInstances.begin(), p.allocatorInstances.end(), [&](unsigned s) {
                return s >= p.slots.size() || p.slots[s].kind != Kind::Allocator; })))
        return {"CR900", "allocator instance premises require the declared instance profile"};
    for (const auto& b : p.blocks)
        for (const auto& i : b.instructions) {
            const bool descriptorOp = i.op == Op::AllocatorCopy || i.op == Op::AllocatorRequire || i.op == Op::AllocatorInvalidate || i.op == Op::ReleaseSized;
            if (i.offset.has_value() != (i.op == Op::ReleaseSized))
                return {"CR900", "base offset operand disagrees with opcode", i.line};
            if (descriptorOp && (!instanceProfile || i.a >= p.slots.size() ||
                    (i.op != Op::AllocatorInvalidate && i.b >= p.slots.size()) ||
                    !accepts(i.op, p.slots[i.a].kind, i.op == Op::AllocatorInvalidate ? Kind::Allocator : p.slots[i.b].kind) ||
                    (i.op == Op::AllocatorCopy && i.a == i.b) || (i.op == Op::AllocatorInvalidate && i.b) ||
                    (i.op == Op::AllocatorRequire && (!p.allocatorInstances.count(i.b) || &i != &b.instructions.back() ||
                     b.guard != Guard::TryAllocSized || b.allocator != i.b))))
                return {"CR900", "allocator descriptor operation outside the instance profile", i.line};
        }
    // Every acquisition in the profile names a declared instance and is
    // immediately preceded by the check of its evaluated descriptor.
    if (instanceProfile && !p.allocatorInstances.empty())
        for (const auto& b : p.blocks)
            if (b.guard == Guard::TryAllocSized &&
                (b.instructions.empty() || b.instructions.back().op != Op::AllocatorRequire))
                return {"CR900", "acquisition lacks an evaluated descriptor instance check", b.line};
    if (!p.integerRecord && !localStorage && !p.allocatorAlignments.empty()) return {"CR900", "alignment outside record profile"};
    if (p.integerRecord) {
        const auto& layout = *p.integerRecord;
        if (!p.scalarSignatureBits || (!sizedInvocation && !parametric) || layout.members.empty() || layout.members.size() > 128 ||
            !layout.alignment || layout.bytes % layout.alignment ||
            (!layout.typed && (!layout.intAlignment || layout.alignment % layout.intAlignment)))
            return {"CR900", "invalid integer record layout"};
        // Members lie inside the record at their own alignment, in declaration
        // order, with pairwise disjoint intervals. Padding belongs to no member.
        std::uint64_t end = 0;
        for (const auto& m : layout.members) {
            const bool pointer = m.type == "ptr" || m.type == "desc" || m.type == "own" || m.type == "fn";
            if ((pointer && ((layout.pointerBits != 32 && layout.pointerBits != 64) || m.bits != layout.pointerBits)) ||
                (!pointer && m.bits != 16 && m.bits != 32 && m.bits != 64))
                return {"CR900", "invalid record member type"};
            const std::uint64_t width = m.bits / 8;
            if (!m.alignment || layout.alignment % m.alignment || m.offset % m.alignment || m.offset < end ||
                m.offset > layout.bytes || width > layout.bytes - m.offset)
                return {"CR900", "overlapping or invalid integer member range"};
            end = std::uint64_t(m.offset) + width;
        }
        for (const auto& entry : p.allocatorAlignments) {
            const unsigned slot = entry.first;
            if (slot >= p.slots.size() || p.slots[slot].kind != Kind::Allocator || !entry.second ||
                std::none_of(p.blocks.begin(),p.blocks.end(),[&](const Block& b) {
                    return b.guard == Guard::TryAllocSized && b.allocator == slot; }))
                return {"CR900", "unbound allocator alignment"};
        }
    }
    if (sizedInvocation) {
        if (!signature || (p.sizeBits != 32 && p.sizeBits != 64) || p.literals.empty())
            return {"CR900", "sized release lacks a typed invocation or target extent"};
        std::set<unsigned> keys;
        for (const auto& lit : p.literals)
            if (lit.symbol >= p.slots.size() || p.slots[lit.symbol].kind != Kind::Symbol ||
                !keys.insert(lit.symbol).second || (p.sizeBits == 32 && lit.bytes > UINT32_MAX))
                return {"CR900", "invalid allocation extent declaration"};
    }
    if (signature) {
        if ((p.aggregate && !localStorage && !entryComposition && !exportComposition) || p.firstMember || p.scalars || (!sizedInvocation && p.sizeBits) || !p.interfaceLayout.empty() ||
            !p.interfaceMember.empty() || !p.interfaceType.empty() || (!sizedInvocation && !p.literals.empty()) ||
            !p.ranges.empty() || !p.prefixes.empty() || !p.metadataResults.empty() ||
            !p.indices.empty() || !p.resizeSizes.empty() || !p.initializedThrough.empty() ||
            std::any_of(p.slots.begin(), p.slots.end(), [](const Slot& s) {
                return s.kind == Kind::Region || s.kind == Kind::Child || s.kind == Kind::View;
            }))
            return {"CR900", "declaration outside shared-entry profile"};
    }
    auto fitsResult = [&](std::int64_t value) {
        if (!p.sharedInput) return fits(signature,value);
        const auto& type = p.sharedInput->resultField.type;
        if (type != "int" && type != "uint" && type != "long" && type != "ulong" &&
            type != "llong" && type != "ullong") return false;
        if (!fits(signature,0)) return false;
        if (type.front() != 'u') return fits(signature,value);
        return value >= 0 && (signature == 64 || static_cast<std::uint64_t>(value) < (std::uint64_t{1} << signature));
    };
    if (p.sharedInput) {
        const auto& formal = *p.sharedInput;
        if (formal.slot >= p.slots.size() || p.slots[formal.slot].kind != Kind::Loan ||
            !fitsResult(formal.onNull))
            return {"CR900", "invalid nullable shared formal"};
    }
    for (const auto& block : p.blocks) {
        const unsigned pc = static_cast<unsigned>(&block - p.blocks.data());
        const unsigned fn = functionAt(pc);
        if ((parametric || (fn && p.localEntries.at(fn).consumedChild)) &&
            (block.guard != Guard::None || block.scalarBranch ||
            std::any_of(block.instructions.begin(),block.instructions.end(),[&](const auto& op) {
                if (const auto& child = p.localEntries.at(fn).consumedChild)
                    return op.op != Op::DestroyWith || op.a != child->operandSlot || op.b != child->allocatorSlot;
                return op.op != Op::ArgumentInt && op.op != Op::DefineInt && op.op != Op::StoreMember;
            }))) return {"CR900","unsupported parametric provider instruction or terminator",block.line};

        auto bound = [&](unsigned slot) {
            if (!fn && !parametric) return true;
            const auto& method = p.localEntries.at(fn);
            if (method.consumedChild && slot == method.consumedChild->operandSlot) return true;
            const auto& slots = method.parameters;
            return std::any_of(slots.begin(),slots.end(),[&](auto f){return f.use != FormalUse::Int && f.slot == slot;});
        };
        for (auto target : block.successors)
            if (functionAt(target) != fn) return {"CR900","edge crosses function boundary",block.line};
        if (block.guard != Guard::None && (!bound(block.slot) ||
            (block.guard == Guard::Resize && !bound(block.destination))))
            return {"CR900","undeclared resource in local function terminator",block.line};
        const bool returns = block.scalarReturn.index() != 0;
        const bool replacement = block.guard == Guard::Resize || block.guard == Guard::Replace;
        const bool sized = block.guard == Guard::TryAllocSized;
        const bool childResize = block.guard == Guard::ResizeChild;
        const bool hasAllocator = sized || replacement || childResize || block.guard == Guard::TryAllocWith;
        const bool typedRequest = p.scalars && (block.guard == Guard::TryAllocWith || block.guard == Guard::Replace);
        if (signature) {
            const bool admittedTerm = returns || (entryComposition && p.factsSlot && block.guard == Guard::Compare &&
                block.successors.size() == 2) || (entryComposition && p.factsSlot && block.guard == Guard::ResizeChild &&
                block.successors.size() == 2) || (entryComposition && p.factsSlot && block.guard == Guard::Dispatch &&
                block.successors.size() == 2) || (exportComposition && (block.guard == Guard::Query ||
                block.guard == Guard::Compare || (sized && block.successors.size() == 2 && block.slot < p.slots.size() &&
                p.slots[block.slot].kind == Kind::Owner && block.extent < p.slots.size() &&
                p.slots[block.extent].kind == Kind::Extent))) || (!p.localEntries.empty() && block.guard == Guard::Resize && !p.integerRecord) || (sizedInvocation && sized && block.successors.size() == 2 &&
                block.slot < p.slots.size() && p.slots[block.slot].kind == Kind::Owner &&
                block.allocator < p.slots.size() && p.slots[block.allocator].kind == Kind::Allocator &&
                std::any_of(p.literals.begin(),p.literals.end(),[&](const ExtentLiteral& l) {
                    return l.symbol == block.extent && l.bytes > 0; })) || (block.guard == Guard::Present &&
                ((p.sharedInput && block.slot == p.sharedInput->slot) || (!p.localEntries.empty() &&
                  block.slot < p.slots.size() && p.slots[block.slot].kind == Kind::Loan) || ((p.integerRecord || !p.localEntries.empty() || (instanceProfile && !p.allocatorInstances.empty())) && block.slot < p.slots.size() &&
                  p.slots[block.slot].kind == Kind::Owner)) && block.successors.size() == 2) ||
                (block.guard == Guard::None && !block.unreachable && !block.scalarBranch);
            if (!admittedTerm || std::any_of(block.instructions.begin(), block.instructions.end(),
                    [&](const Instruction& i) {
                        if (!p.localEntries.empty() && i.a < p.slots.size() &&
                            ((i.op == Op::SetNull && p.slots[i.a].kind == Kind::Loan) ||
                             (i.op == Op::Exclusive && p.slots[i.a].kind == Kind::Owner))) return false;
                        if (ownedComposition && i.a < p.slots.size() && i.b < p.slots.size() &&
                            ((i.op == Op::SetNull && isField(*p.aggregate,i.a)) ||
                             (i.op == Op::Move && isField(*p.aggregate,i.a) != isField(*p.aggregate,i.b) &&
                              i.a != p.aggregate->root && i.b != p.aggregate->root))) return false;
                        if (localStorage && (i.op == Op::DestroyWith || i.op == Op::StoreRoot || i.op == Op::LoadRoot || i.op == Op::End)) return false;
                        if (!p.localEntries.empty() && (i.op == Op::ArgumentInt || i.op == Op::CallLocal || i.op == Op::DestroyWith)) return false;
                        if (p.integerRecord && instanceProfile && !p.allocatorInstances.empty() &&
                            (i.op == Op::StoreDescriptor || i.op == Op::LoadDescriptor)) return false;
                        if (p.integerRecord && (i.op == Op::LoadMember || i.op == Op::StoreMember ||
                            i.op == Op::StorePointer || i.op == Op::TestPointer ||
                            (i.op == Op::Shared && i.a < p.slots.size() && p.slots[i.a].kind == Kind::Owner) ||
                            i.op == Op::End || i.op == Op::DestroyWith)) return false;
                        if (instanceProfile && (i.op == Op::ReleaseSized || i.op == Op::AllocatorCopy || i.op == Op::AllocatorRequire || i.op == Op::AllocatorInvalidate)) return false;
                        if (exportComposition && (i.op == Op::ValueInput || i.op == Op::ValueSet || i.op == Op::StoreValue ||
                            i.op == Op::StoreFunction || i.op == Op::ExportRecord || i.op == Op::ExportNull)) return false;
                        if (entryComposition && p.entryRecord && !p.entryRecord->scalars.empty() &&
                            (i.op == Op::LoadValue || i.op == Op::StoreValue)) return false;
                        if (entryComposition && p.factsSlot &&
                            (i.op == Op::ValueArith || i.op == Op::ValueScale || i.op == Op::ValueSet ||
                             i.op == Op::CopyBytes)) return false;
                        return i.op != Op::DefineInt && i.op != Op::NotEqualInt && i.op != Op::ReadField && i.op != Op::DestroySizedValue; }))
                return {"CR900", "unsupported instruction in shared-entry profile", block.line};
        }
        if (typedRequest != block.byteTerm.has_value())
            return {"CR900", "missing or extraneous typed request operand", block.line};
        if (p.scalarSignatureBits && std::any_of(block.successors.begin(), block.successors.end(),
                [&](unsigned target) { return target <= static_cast<unsigned>(&block - p.blocks.data()); }))
            return {"CR902", "scalar-only replay requires forward control flow", block.line};
        if (signature && std::any_of(block.successors.begin(), block.successors.end(),
                [&](unsigned target) { return target >= p.blocks.size(); }))
            return {"CR900", "invalid function successor", block.line};
        if ((block.guard == Guard::None && block.slot) || (!hasAllocator && block.allocator) ||
            (!replacement && !childResize && block.destination) || (!sized && !replacement && !childResize && block.extent) ||
            (!childResize && block.request))
            return {"CR900", "operand outside terminator schema", block.line};
        if (block.guard < Guard::None || block.guard > Guard::Dispatch || (block.guard == Guard::Dispatch) != block.dispatch.has_value() ||
            (block.resizeFailure != ResizeFailure::Preserve &&
             !(block.guard == Guard::Resize && block.resizeFailure == ResizeFailure::Consume)) ||
            (block.positiveRequest && !(block.guard == Guard::TryAllocWith && block.byteTerm)))
            return {"CR900", "invalid guarded operation operands", block.line};
        if ((returns || block.unreachable) && (block.guard != Guard::None || block.scalarBranch ||
             !block.successors.empty() || (returns && block.unreachable)))
            return {"CR900", "contradictory block terminators", block.line};
        if (block.unreachable && (!block.instructions.empty() || !p.scalars))
            return {"CR900", "invalid unreachable block", block.line};
        if (block.valueCondition) {
            const auto site = *block.valueCondition;
            if (!signature || p.localEntries.empty() || fn || block.guard != Guard::None ||
                block.scalarBranch || returns || block.unreachable || block.successors.size() != 2 ||
                site.block > pc || functionAt(site.block) != fn ||
                site.instruction >= p.blocks[site.block].instructions.size() ||
                !producesScalar(p.blocks[site.block].instructions[site.instruction]))
                return {"CR900","invalid scalar condition or definition",block.line};
        }
        if (block.scalarBranch) {
            const auto& branch = *block.scalarBranch;
            if (!p.scalars || !validScalarBranch(*p.scalars, branch) || block.guard != Guard::None)
                return {"CR900", "invalid scalar branch", block.line};
            std::vector<unsigned> targets;
            if (branch.mask != "false") targets.push_back(branch.yes);
            if (branch.mask != "true") targets.push_back(branch.no);
            if (targets != block.successors)
                return {"CR900", "scalar branch disagrees with successors", block.line};
        }
        if (returns && p.localEntries.count(fn) && p.localEntries.at(fn).returnsVoid)
            return {"CR900", "scalar result in void function", block.line};
        if (returns && !signature)
            return {"CR900", "scalar return lacks a function signature", block.line};
        if (auto literal = std::get_if<std::int64_t>(&block.scalarReturn);
            literal && !fitsResult(*literal))
            return {"CR900", "return literal outside result type", block.line};
        if (auto site = std::get_if<DefinitionSite>(&block.scalarReturn);
            site && (functionAt(site->block) != fn || site->block > static_cast<unsigned>(&block - p.blocks.data()) ||
                site->instruction >= p.blocks[site->block].instructions.size() ||
                !producesScalar(p.blocks[site->block].instructions[site->instruction])))
            return {"CR900", "scalar return lacks its producing instruction", block.line};
        for (const auto& i : block.instructions) {
            const bool slice = i.op == Op::ScalarSlice || i.op == Op::ScalarSliceRead;
            const bool bytes = i.op == Op::ScalarByteRead || i.op == Op::ScalarByteWrite;
            const bool valueOperand = i.op == Op::ValueInput || i.op == Op::ValueSet || i.op == Op::StoreValue ||
                                      i.op == Op::LoadValue || i.op == Op::ValueArith || i.op == Op::ValueScale ||
                                      i.op == Op::CopyBytes;
            if (i.op < Op::Alloc || i.op > Op::CopyBytes || (i.op != Op::CallLocal && !i.arguments.empty()) || (i.op == Op::ExportNull && i.a) ||
                (!binary(i.op) && !slice && !bytes && !valueOperand && i.op != Op::StoreDescriptor && i.op != Op::LoadDescriptor && i.b) ||
                (!slice && !bytes && i.endTerm) || (!slice && i.lengthTerm) ||
                (i.op != Op::ScalarSliceRead && i.indexTerm))
                return {"CR900", "operand outside instruction schema", i.line};
            if (i.operands.has_value() != (i.op == Op::NotEqualInt))
                return {"CR900","comparison operand schema mismatch",i.line};
            if (i.operands) {
                if (!signature || p.sharedInput || i.a) return {"CR900","comparison outside scalar invocation",i.line};
                for (auto site : *i.operands) {
                    const auto use = static_cast<unsigned>(&i - block.instructions.data());
                    if (site.block > pc || (site.block == pc && site.instruction >= use) ||
                        functionAt(site.block) != fn || site.instruction >= p.blocks[site.block].instructions.size() ||
                        !producesScalar(p.blocks[site.block].instructions[site.instruction]))
                        return {"CR900","comparison lacks its defining operand",i.line};
                }
            }
            if (i.literal.has_value() != (i.op == Op::DefineInt || i.op == Op::StorePointer || i.op == Op::StoreFunction ||
                                          i.op == Op::LoadValue || i.op == Op::CopyBytes) ||
                (i.op == Op::DefineInt && (i.a || !signature || !fits(signature,*i.literal))) ||
                (i.op == Op::StorePointer && *i.literal != 0 && *i.literal != 1))
                return {"CR900", "invalid scalar definition", i.line};
            if (i.op == Op::ArgumentInt && ((!fn && !parametric) || i.a >= p.localEntries.at(fn).parameters.size() || p.localEntries.at(fn).parameters[i.a].use != FormalUse::Int)) return {"CR900","scalar parameter outside provider",i.line};
            if (i.op == Op::CallLocal) {
                auto entry = p.localEntries.find(i.a);
                if (fn || parametric || entry == p.localEntries.end() || entry->second.parameters.size() != i.arguments.size())
                    return {"CR900","invalid local call binding",i.line};
                std::set<unsigned> resources;
                for (unsigned j = 0; j < i.arguments.size(); ++j) {
                    auto formal = entry->second.parameters[j];
                    if (const auto* slot = std::get_if<unsigned>(&i.arguments[j])) {
                        if (formal.use == FormalUse::Int || *slot >= p.slots.size() || !resources.insert(*slot).second ||
                            p.slots[*slot].kind != p.slots[formal.slot].kind)
                            return {"CR900","incompatible actual resource place",i.line};
                    } else {
                        const auto site = std::get<DefinitionSite>(i.arguments[j]);
                        const auto use = static_cast<unsigned>(&i - block.instructions.data());
                        if (formal.use != FormalUse::Int || site.block > pc || (site.block == pc && site.instruction >= use) ||
                            functionAt(site.block) != fn || site.instruction >= p.blocks[site.block].instructions.size() ||
                            !producesScalar(p.blocks[site.block].instructions[site.instruction]))
                            return {"CR900","incompatible actual scalar definition",i.line};
                    }
                }
            }
            if ((fn || parametric) && i.op != Op::NotEqualInt && i.op != Op::DefineInt && i.op != Op::ArgumentInt &&
                (!bound(i.a) || (i.op == Op::Shared && !bound(i.b))))
                return {"CR900","undeclared resource in local function instruction",i.line};
            const bool memberSize = i.op == Op::ReleaseSized && i.projection;
            if (i.value.has_value() != ((i.op == Op::DestroySizedValue || i.op == Op::ReleaseSized || i.op == Op::StoreMember ||
                                         i.op == Op::StoreRoot) && !memberSize))
                return {"CR900", "scalar use disagrees with opcode", i.line};
            if (memberSize) {
                // Only the premised entry child, sized by its premised extent member.
                // The member must be an unsigned size-width integer of the record; whether
                // it is the related extent member is judged by execution (CR008).
                const auto& c = entryComposition ? p.entryRecord->child : std::optional<EntryChild>{};
                const auto m = entryComposition && i.projection->member < p.integerRecord->members.size() ?
                    p.integerRecord->members[i.projection->member] : RecordMember{};
                if (!c || i.a != c->slot || i.b >= p.slots.size() || p.slots[i.b].kind != Kind::Allocator ||
                    i.projection->record != p.integerRecord->record || m.bits != p.sizeBits ||
                    (m.type != "uint" && m.type != "ulong" && m.type != "ullong") ||
                    i.projection->type != m.type || i.projection->bits != m.bits ||
                    i.projection->bitOffset != std::uint64_t(m.offset)*8)
                    return {"CR900", "invalid member-sized release operands", i.line};
                const auto pc = static_cast<unsigned>(&block - p.blocks.data());
                const auto use = static_cast<unsigned>(&i - block.instructions.data());
                const auto base = *i.offset;
                if (!signature || functionAt(base.block) != fn || base.block > pc || (base.block == pc && base.instruction >= use) ||
                    base.instruction >= p.blocks[base.block].instructions.size() ||
                    !producesScalar(p.blocks[base.block].instructions[base.instruction]))
                    return {"CR900", "invalid released base offset operand", i.line};
            }
            if (i.value) {
                if (!signature) return {"CR900", "sized release requires invocation execution", i.line};
                const auto pc = static_cast<unsigned>(&block - p.blocks.data());
                const auto use = static_cast<unsigned>(&i - block.instructions.data());
                const auto site = *i.value;
                if ((i.a >= p.slots.size() || (p.slots[i.a].kind != Kind::Owner &&
                    !(i.op == Op::StoreMember && p.slots[i.a].kind == Kind::Loan))) || functionAt(site.block) != fn ||
                    ((i.op == Op::DestroySizedValue || i.op == Op::ReleaseSized) && (i.b >= p.slots.size() || p.slots[i.b].kind != Kind::Allocator)) ||
                    site.block > pc || (site.block == pc && site.instruction >= use) ||
                    site.instruction >= p.blocks[site.block].instructions.size() ||
                    !producesScalar(p.blocks[site.block].instructions[site.instruction]))
                    return {"CR900", "invalid sized release operands", i.line};
                if (i.offset) {
                    const auto base = *i.offset;
                    if (functionAt(base.block) != fn || base.block > pc || (base.block == pc && base.instruction >= use) ||
                        base.instruction >= p.blocks[base.block].instructions.size() ||
                        !producesScalar(p.blocks[base.block].instructions[base.instruction]))
                        return {"CR900", "invalid released base offset operand", i.line};
                }
            }
            if (returns && exports(i.op))
                return {"CR900", "resource export conflicts with scalar return", i.line};
            if (p.integerRecord && (i.op == Op::Shared || i.op == Op::End || i.op == Op::DestroyWith)) {
                if (i.a >= p.slots.size() || (binary(i.op) && i.b >= p.slots.size()) ||
                    !accepts(i.op,p.slots[i.a].kind,binary(i.op) ? p.slots[i.b].kind : p.slots[i.a].kind))
                    return {"CR900", "invalid record permission or release operands", i.line};
            }
            const bool root = i.op == Op::StoreRoot || i.op == Op::LoadRoot;
            if (root != i.rootScalar.has_value()) return {"CR900","scalar root operand disagrees with opcode",i.line};
            if (root) {
                const auto& r = *i.rootScalar;
                if (!localStorage || p.integerRecord || !projected || !signature || r.bits != signature ||
                    !r.alignment || (r.bits/8)%r.alignment || r.field.receiver != p.aggregate->root ||
                    i.a >= p.slots.size() || p.slots[i.a].kind != Kind::Owner || !isField(*p.aggregate,i.a))
                    return {"CR900","invalid scalar root place",i.line};
            }
            const bool typed = i.op == Op::LoadMember || i.op == Op::StoreMember;
            const bool pointer = i.op == Op::StorePointer || i.op == Op::TestPointer;
            const bool descriptor = i.op == Op::StoreDescriptor || i.op == Op::LoadDescriptor;
            // Value and designator stores were validated with the exported-record composition.
            if (i.op == Op::StoreValue || i.op == Op::StoreFunction || i.op == Op::LoadValue || i.op == Op::ValueArith ||
                i.op == Op::ValueScale) continue;
            if (descriptor) {
                // A descriptor member references allocator storage; only inside the
                // allocator-instance profile, where that storage carries a designation.
                if (!p.integerRecord || !instanceProfile || p.allocatorInstances.empty() || !i.projection ||
                    i.a >= p.slots.size() || i.b >= p.slots.size() || p.slots[i.b].kind != Kind::Allocator ||
                    (p.slots[i.a].kind != Kind::Loan && (i.op == Op::LoadDescriptor || p.slots[i.a].kind != Kind::Owner)) ||
                    i.projection->record != p.integerRecord->record ||
                    i.projection->member >= p.integerRecord->members.size() || i.literal ||
                    p.integerRecord->members[i.projection->member].type != "desc" ||
                    i.projection->bitOffset != std::uint64_t(p.integerRecord->members[i.projection->member].offset)*8)
                    return {"CR900", "unbound descriptor member operand", i.line};
                continue;
            }
            if (i.projection.has_value() != (i.op == Op::ReadField || typed || pointer || memberSize))
                return {"CR900", "field projection disagrees with opcode", i.line};
            if ((typed || pointer) && (!p.integerRecord || i.a >= p.slots.size() ||
                    (p.slots[i.a].kind != Kind::Loan &&
                     (i.op == Op::LoadMember || i.op == Op::TestPointer || p.slots[i.a].kind != Kind::Owner)) ||
                    i.projection->record != p.integerRecord->record ||
                    i.projection->member >= p.integerRecord->members.size() ||
                    (pointer && i.literal.has_value() != (i.op == Op::StorePointer))))
                return {"CR900", "unbound typed memory operand", i.line};
            if (typed || pointer) {
                const auto& m = p.integerRecord->members[i.projection->member];
                if ((typed && (m.type == "ptr" || m.type == "desc" || i.projection->type != m.type || i.projection->bits != m.bits)) ||
                    (pointer && m.type != "ptr") || i.projection->bitOffset != std::uint64_t(m.offset)*8)
                    return {"CR900", "unbound typed memory operand", i.line};
            }
            if (i.op == Op::ReadField && (!p.sharedInput || i.a != p.sharedInput->slot ||
                    !(*i.projection == p.sharedInput->resultField)))
                return {"CR900", "field instruction disagrees with entry declaration", i.line};
        }
    }
    if (p.scalarSignatureBits) {
        if (p.blocks.empty()) return {"CR900", "missing invocation entry"};
        std::vector<unsigned> costs(p.blocks.size(),1);
        std::vector<unsigned> exits(p.blocks.size(),1);
        for (size_t pc = p.blocks.size(); pc-- > 0;) {
            const auto& block = p.blocks[pc];
            unsigned suffix = 0, leaves = 0;
            const bool selectsOne = block.valueCondition || block.guard == Guard::Present;
            for (unsigned target : block.successors) {
                suffix = selectsOne ? std::max(suffix,costs[target]) : std::min(maxStates+1,suffix+costs[target]);
                leaves = selectsOne ? std::max(leaves,exits[target]) : std::min(maxStates+1,leaves+exits[target]);
            }
            costs[pc] = std::min(maxStates+1,suffix+1);
            exits[pc] = std::max(1u,leaves);
            for (auto it = block.instructions.rbegin(); it != block.instructions.rend(); ++it) {
                if (it->op != Op::CallLocal) continue;
                costs[pc] = std::min(maxStates+1,1+costs[it->a]+exits[it->a]*costs[pc]);
                exits[pc] = std::min(maxStates+1,exits[it->a]*exits[pc]);
            }
        }
        if (costs.front() > maxStates)
            return {"CR901", "invocation proof search budget exceeded"};
    }
    return {};
}

// A successful return's state immediately before its export instruction.
// ---- Interface identity (L3a): the port of Lean `section InterfaceIdentity` ----
// A member's configured byte span: an integer member's width, otherwise a pointer.
std::optional<std::pair<unsigned,unsigned>> memberSpan(const Program& p, unsigned member) {
    if (!p.integerRecord || member >= p.integerRecord->members.size()) return {};
    const auto& m = p.integerRecord->members[member];
    const bool integer = m.type != "ptr" && m.type != "desc" && m.type != "own" && m.type != "fn";
    return std::make_pair(m.offset, (integer ? m.bits : p.integerRecord->pointerBits) / 8);
}
bool disjointSpan(std::pair<unsigned,unsigned> a, std::pair<unsigned,unsigned> b) {
    return static_cast<std::uint64_t>(a.first) + a.second <= b.first ||
           static_cast<std::uint64_t>(b.first) + b.second <= a.first;
}
// Lean `recordWrites`: the record bytes an admitted operation writes; nullopt when its effect on the
// table is not established (refused beside an interface).
std::optional<std::vector<std::pair<unsigned,unsigned>>> recordWrites(const Program& p, const Instruction& i) {
    using Spans = std::vector<std::pair<unsigned,unsigned>>;
    auto member = [&](unsigned m) -> std::optional<Spans> {
        if (const auto span = memberSpan(p, m)) return Spans{*span};
        return {};
    };
    switch (i.op) {
    case Op::StoreMember: case Op::StorePointer: case Op::StoreDescriptor: case Op::StoreValue: case Op::StoreFunction:
        if (!i.projection) return {};
        return member(i.projection->member);
    case Op::Move: case Op::SetNull: {
        const unsigned dst = i.op == Op::Move ? i.b : i.a;
        if (const auto f = p.ownedFields.find(dst); f != p.ownedFields.end()) return member(f->second.second);
        return Spans{};
    }
    case Op::Shared: case Op::Exclusive: case Op::End: case Op::LoadMember: case Op::TestPointer:
    case Op::LoadDescriptor: case Op::LoadValue: case Op::DefineInt: case Op::NotEqualInt: case Op::ValueArith:
    case Op::ValueScale: case Op::ValueSet: case Op::ValueInput: case Op::CopyBytes: case Op::Destroy:
    case Op::DestroyWith: case Op::DestroySizedValue: case Op::ReleaseSized: case Op::AllocatorCopy:
    case Op::AllocatorRequire:
        return Spans{};
    default:
        return {};
    }
}
// Lean `termWritesNoRecord`.
bool termWritesNoRecord(const Block& b) {
    switch (b.guard) {
    case Guard::Resize: case Guard::Replace: return false;
    case Guard::TryAllocSized: return !b.allocationField;
    default: return !b.allocationField;
    }
}
// Lean `interfaceFootprintOk`: a program carrying an entry interface is admitted only if every record
// write's footprint is established and disjoint from the configured table.
bool interfaceFootprintOk(const Program& p) {
    if (!p.interfaceTable || !p.entryInterface) return true;
    for (const auto& b : p.blocks) {
        if (!termWritesNoRecord(b)) return false;
        for (const auto& i : b.instructions) {
            const auto writes = recordWrites(p, i);
            if (!writes) return false;
            for (const auto& w : *writes) if (!disjointSpan(w, *p.interfaceTable)) return false;
        }
    }
    return true;
}

// A captured exit: the state reaching an export or a borrowed return, and (L1) a borrowed return's
// int value (none for a void return or an export).
struct CapturedExit { State state; Op op; std::optional<std::int64_t> value = {}; };

// L3b: a dispatch block's admission and its outcome states (defined with the closure helpers below).
namespace {
Result dispatchStep(const Program& p, const State& f, const Block& b, std::vector<std::pair<unsigned, State>>& out);
}  // namespace

static Result analyze(const Program& p, std::string* witness, std::optional<std::int64_t> expected = {},
                      const std::vector<State>* starts = nullptr, std::vector<CapturedExit>* exits = nullptr,
                      bool vacantReturns = false) {
    if (auto form = checkInstructionForms(p); !form.code.empty()) return form;
    if (!interfaceFootprintOk(p))
        return {"CR008", "an operation's record-write footprint is not established disjoint from the interface table"};
    if (p.localEntries.count(0)) return {"CR902","parametric entry requires provider certificate"};
    if (p.sharedInput || (witness && p.scalarSignatureBits))
        return {"CR902", "nullable shared entry and scalar return require typed witness replay"};
    const bool projected = std::any_of(p.blocks.begin(),p.blocks.end(),
        [](const Block& b) { return b.allocationField.has_value(); });
    if (projected && witness)
        return {"CR902","slot-only witness cannot replay projected allocation"};
    Result schema = validate(p);
    if (!schema.code.empty()) return schema;
    using Item = std::pair<unsigned, State>;
    // Entry states: the program's own premised entry, or explicitly supplied states.
    std::vector<State> seeds;
    if (starts) seeds = *starts;
    else {
        seeds.push_back(entryState(p));
        for (auto& alternative : entryStates(p)) seeds.push_back(std::move(alternative));
    }
    if (seeds.empty()) return {"CR902", "no entry state"};
    Item entry{0, seeds.front()};
    struct Witness { unsigned block; size_t parent; };
    constexpr size_t root = 0;
    std::vector<Witness> witnesses{{0, root}};
    std::map<Item, size_t> seen{{entry, root}};
    std::deque<Item> queue{entry};
    for (size_t k = 1; k < seeds.size(); ++k)
        if (Item other{0, std::move(seeds[k])}; seen.emplace(other, root).second) queue.push_back(std::move(other));
    auto explain = [&](Result error, size_t id) {
        std::vector<unsigned> path;
        for (;;) {
            path.push_back(witnesses[id].block);
            if (id == root) break;
            id = witnesses[id].parent;
        }
        std::reverse(path.begin(),path.end());
        error.message += " (possible IR block path";
        for (unsigned block : path) error.message += " " + std::to_string(block);
        error.message += ")";
        return error;
    };
    while (!queue.empty()) {
        const auto index = queue.front().first;
        auto current = std::move(queue.front().second);
        auto& state = current.bindings;
        queue.pop_front();
        const auto witness = seen.at({index,current});
        auto schedule = [&](unsigned target, State reached) {
            Item next{target,std::move(reached)};
            if (seen.emplace(next,witnesses.size()).second) {
                witnesses.push_back({target,witness});
                queue.push_back(std::move(next));
            }
        };
        // Scalar environments are invocation-local. Resource effects operate on
        // actual places in the existing store, including all outstanding loans.
        auto actual = [&](unsigned formal) {
            return current.call ? current.call->places.at(formal) : formal;
        };
        const auto& sourceBlock = p.blocks[index];
        // M3 (Lean evaluateEffects): while a child replacement is pending, a block may only install
        // it, re-relate the extent member and compute scalars.
        if (resizesChild(p) && current.pending && current.cursor == 0 &&
            std::any_of(sourceBlock.instructions.begin(), sourceBlock.instructions.end(),
                        [](const Instruction& i) { return !pendingAllows(i.op); }))
            return explain({"CR003", "operation outside the replacement sequence while a child replacement is pending",
                            sourceBlock.line}, witness);
        bool dispatched = false;
        for (unsigned ordinal = current.cursor; ordinal < sourceBlock.instructions.size(); ++ordinal) {
            auto i = sourceBlock.instructions[ordinal];
            if (i.op == Op::CallLocal) {
                SuspendedCall caller{index,ordinal,current.definitions,{},{}};
                const auto& formals = p.localEntries.at(i.a).parameters;
                for (unsigned j = 0; j < formals.size(); ++j) {
                    const auto formal = formals[j];
                    if (formal.use != FormalUse::Int) {
                        auto slot = std::get<unsigned>(i.arguments[j]);
                        const int binding = state[slot];
                        if (formal.use != FormalUse::Place &&
                            !(binding == knownNull && formal.use == FormalUse::NullableShared)) {
                            const bool exclusive = formal.use == FormalUse::Exclusive;
                            const int parent = (exclusive ? -binding : binding) - 2;
                            if (parent < 0 || static_cast<unsigned>(parent) >= state.size() ||
                                p.slots[parent].kind != Kind::Owner || vacant(state[parent]) || borrowed(state,slot) ||
                                (exclusive && conflictingWriterAccess(state,parent,slot)))
                                return explain({"CR003","actual argument lacks required live permission",i.line},witness);
                        }
                        caller.places.emplace(formal.slot,slot);
                    } else {
                        auto site = std::get<DefinitionSite>(i.arguments[j]);
                        auto found = current.definitions.find({site.block,site.instruction});
                        if (found == current.definitions.end())
                            return explain({"CR008","call uses unexecuted scalar argument",i.line},witness);
                        caller.arguments.emplace(j,found->second);
                    }
                }
                if (const auto& c = p.localEntries.at(i.a).consumedChild) {
                    const auto root = p.aggregate->root;
                    const auto loan = std::get<unsigned>(i.arguments[c->receiverOrdinal]);
                    const auto parent = current.allocations.find(root);
                    if (parent == current.allocations.end() || state[loan] != -static_cast<int>(root)-2)
                        return explain({"CR003","exclusive permission does not designate the receiver",i.line},witness);
                    const auto relation = std::make_tuple(parent->second.incarnation,c->record,c->member);
                    std::optional<unsigned> child;
                    for (auto slot : p.aggregate->fields) {
                        auto live = current.allocations.find(slot);
                        if (borrowed(state,slot)) return explain({"CR003","conflicting descendant permission",i.line},witness);
                        if (live == current.allocations.end() || live->second.installed != relation) continue;
                        if (child || live->second.allocator != c->allocatorSlot || state[slot] != allocatorTag(c->allocatorSlot))
                            return explain({"CR003","invalid designated child relationship",i.line},witness);
                        child = slot;
                    }
                    if (!child) return explain({"CR003","missing installed child",i.line},witness);
                    caller.places.emplace(c->operandSlot,*child);
                }
                current.call = std::move(caller);
                current.definitions.clear();
                current.cursor = 0;
                schedule(i.a,std::move(current));
                dispatched = true;
                break;
            }
            if (i.op == Op::ArgumentInt) {
                current.definitions[{index,ordinal}] = current.call->arguments.at(i.a);
                continue;
            }
            if (current.call && i.op != Op::NotEqualInt && i.op != Op::DefineInt) {
                i.a = actual(i.a);
                if (i.op == Op::Shared) i.b = actual(i.b);
            }
            if (exits && (i.op == Op::ExportRecord || i.op == Op::ExportNull))
                exits->push_back({current, i.op});
            auto result = step(p, i, current, DefinitionSite{index,ordinal});
            if (!result.code.empty()) return explain(std::move(result),witness);
        }
        if (dispatched) {
            if (seen.size() > maxStates) return {"CR901","reachable state limit exceeded"};
            continue;
        }
        current.cursor = 0;
        const auto& block = sourceBlock;
        const unsigned slot = block.guard == Guard::None ? 0 : actual(block.slot);
        const unsigned destination = block.guard == Guard::Resize ? actual(block.destination) : block.destination;
        if (block.unreachable) return {"CR902", "reached an unverified scalar continuation", block.line};
        if (block.successors.empty()) {
            const bool voidReturn = current.call && p.localEntries.at(
                p.blocks[current.call->block].instructions[current.call->instruction].a).returnsVoid;
            if (p.scalarSignatureBits && !voidReturn && !p.voidResult && !p.pointerResult) {
                if (std::holds_alternative<std::monostate>(block.scalarReturn))
                    return explain({"CR008", "missing scalar result", block.line},witness);
                if (const auto* use = std::get_if<DefinitionSite>(&block.scalarReturn);
                    use && !current.definitions.count({use->block,use->instruction}))
                    return explain({"CR008", "scalar return uses an unexecuted definition", block.line},witness);
            }
            if (current.call) {
                const auto* literal = std::get_if<std::int64_t>(&block.scalarReturn);
                const auto* site = std::get_if<DefinitionSite>(&block.scalarReturn);
                std::optional<std::int64_t> result;
                if (literal) result = *literal;
                else if (site) result = current.definitions.at({site->block,site->instruction});
                auto caller = std::move(*current.call);
                current.call.reset();
                current.definitions = std::move(caller.definitions);
                if (result) current.definitions[{caller.block,caller.instruction}] = *result;
                current.cursor = caller.instruction + 1;
                schedule(caller.block,std::move(current));
                if (seen.size() > maxStates) return {"CR901","reachable state limit exceeded"};
                continue;
            }
            if (expected) {
                if (!p.scalarSignatureBits) return {"CR900","scalar postcondition requires a signed int invocation"};
                auto literal = std::get_if<std::int64_t>(&block.scalarReturn);
                auto site = std::get_if<DefinitionSite>(&block.scalarReturn);
                if ((literal ? *literal : current.definitions.at({site->block,site->instruction})) != *expected)
                    return explain({"CR008","return value violates its postcondition",block.line},witness);
            }
            if ((!p.interfaceLayout.empty() || (p.aggregate && p.aggregate->mode && p.aggregate->mode != PackageMode::Consume)) &&
                (block.instructions.empty() || !exports(block.instructions.back().op)))
                return explain({"CR007", "missing owning interface return"}, witness);
            if (vacantReturns && exits) {  // M1.2: a null-start return, with its int value (nullableSummaryOf)
                std::optional<std::int64_t> value;
                if (const auto* literal = std::get_if<std::int64_t>(&block.scalarReturn)) value = *literal;
                else if (const auto* site = std::get_if<DefinitionSite>(&block.scalarReturn))
                    if (const auto d = current.definitions.find({site->block,site->instruction});
                        d != current.definitions.end()) value = d->second;
                exits->push_back({current, Op::End, value});
            }
            if (p.receiver && !vacantReturns) {
                // A borrowed receiver is given back at every return: checked on the actual
                // exit state, never assumed from the entry.
                if (exits) {  // the state reaching this return, with its int value (L1 closure reports)
                    std::optional<std::int64_t> value;
                    if (const auto* literal = std::get_if<std::int64_t>(&block.scalarReturn)) value = *literal;
                    else if (const auto* site = std::get_if<DefinitionSite>(&block.scalarReturn))
                        if (const auto d = current.definitions.find({site->block,site->instruction});
                            d != current.definitions.end()) value = d->second;
                    exits->push_back({current, Op::End, value});
                }
#ifdef CRUST_FAULT_INJECTION
                // DC1 qualification only: CRUST_REBASE_NORMALIZE reads the exit check through `rebaseFrame root inst`
                // (the normalized exit of DirectRecord.lean's dc1_root_allocation_unobservable).
                if (std::getenv("CRUST_REBASE_NORMALIZE")) {
                    auto normal = current;
                    auto normalBindings = state;
                    const auto& e = *p.entryRecord;
                    const auto isAllocatorTag = [](int t) { return t >= firstAllocatorTag && t < firstParkedTag; };
                    if (auto a = normal.allocations.find(e.root); a != normal.allocations.end()) a->second.allocator = e.instance;
                    if (e.root < normalBindings.size() && isAllocatorTag(normalBindings[e.root]))
                        normalBindings[e.root] = allocatorTag(e.instance);
                    if (e.root < normal.bindings.size() && isAllocatorTag(normal.bindings[e.root]))
                        normal.bindings[e.root] = allocatorTag(e.instance);
                    auto returnedN = borrowedReturn(p, normal, normalBindings);
                    if (!returnedN.code.empty()) { returnedN.line = block.line; return explain(std::move(returnedN), witness); }
                } else {
#endif
                auto returned = borrowedReturn(p, current, state);
                if (!returned.code.empty()) { returned.line = block.line; return explain(std::move(returned), witness); }
#ifdef CRUST_FAULT_INJECTION
                }
#endif
                auto rest = state;
                rest[p.entryRecord->root] = empty;
                if (p.entryRecord->child) rest[p.entryRecord->child->slot] = empty;
                for (unsigned n = 0; n < rest.size(); ++n)
                    if (!vacant(rest[n])) return explain({"CR004", p.slots[n].name + " remains live at return"},witness);
            } else
            for (unsigned n = 0; n < state.size(); ++n)
                if (!vacant(state[n])) return explain({"CR004", p.slots[n].name + " remains live at return"},witness);
        }
        const bool creates = block.guard == Guard::TryAlloc || block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized;
        if (p.aggregate && block.guard != Guard::None && block.guard != Guard::Query && block.guard != Guard::Compare &&
            block.guard != Guard::ResizeChild && block.guard != Guard::Dispatch) {
            auto access = fieldAccess(*p.aggregate, state, slot, block.line);
            if (!access.code.empty()) return explain(std::move(access), witness);
        }
        if (block.allocationField &&
            (!current.allocations.count(block.allocationField->receiver) || borrowed(state,slot)))
            return explain({"CR003","projected allocation requires live receiver storage and available destination",block.line},witness);
        if (creates && !vacant(state[slot]))
            return explain({"CR002", p.slots[slot].name + " already owns a resource", block.line}, witness);
        if (block.guard == Guard::Present && state[slot] == empty)
            return explain({"CR001", p.slots[slot].name + " has no initialized pointer to test", block.line}, witness);
        if (block.guard == Guard::Present && p.slots[slot].kind == Kind::Loan && state[slot] != knownNull) {
            const int parent = state[slot] - 2;
            if (parent < 0 || static_cast<unsigned>(parent) >= state.size() ||
                p.slots[parent].kind != Kind::Owner || vacant(state[parent]))
                return explain({"CR003","nullable shared argument has no live backing",block.line},witness);
        }
        if (block.guard == Guard::Resize) {
            for (const auto& request : p.resizeSizes) {
                if (request.block != index) continue;
                if (p.aggregate && (vacant(state[p.aggregate->root]) || borrowed(state, p.aggregate->root)))
                    return explain({"CR003", "allocation request requires accessible aggregate metadata", block.line}, witness);
                if (literalBytes(p, current.extents[request.metadata]) != literalBytes(p, static_cast<int>(block.extent)))
                    return explain({"CR008", "allocation request differs from current scalar metadata", block.line}, witness);
            }
            if (!vacant(state[destination]) || borrowed(state, slot) || borrowed(state, destination))
                return explain({"CR003", "resize conflicts with an occupied result or live loan", block.line}, witness);
            if (state[slot] != knownNull) {
                if (state[slot] != allocatorTag(block.allocator))
                    return explain({"CR006", "resize requires initialized null or matching live allocator", block.line}, witness);
                const auto capacity = literalBytes(p, current.extents[slot]);
                const auto initialized = current.prefixes[slot];
                if (!capacity || *capacity == 0 || !initialized || *initialized > *capacity)
                    return explain({"CR008", "resize requires a valid byte allocation and initialized prefix", block.line}, witness);
            }
        }
        if (block.guard == Guard::Replace) {
            if (current.prefixes[slot])
                return explain({"CR008", "replacement of a tracked initialized prefix requires a preservation contract", block.line}, witness);
            if (state[slot] != allocatorTag(block.allocator))
                return explain({"CR006", "replacement requires matching live allocation", block.line}, witness);
            if (borrowed(state, slot) || !vacant(state[destination]))
                return explain({"CR003", "replacement conflicts with a loan or occupied result", block.line}, witness);
            const auto bytes = literalBytes(p, extentValue(p, current, block.extent));
            if (bytes && !*bytes)
                return explain({"CR008", "positive replacement cannot request zero bytes", block.line}, witness);
            if (current.extents[slot] == unknownExtent || extentValue(p, current, block.extent) == unknownExtent)
                return explain({"CR008", "unestablished replacement extent", block.line}, witness);
        }
        // M3 (Lean resizeChildAdmitted, resizeChildStores): the child is the receiver's live child,
        // installed in the record lifetime at its member and related to its extent member, with no
        // replacement pending; `old` denotes exactly the symbol that member holds; the allocator
        // designates the child's instance; the result is vacant; neither is lent; and the request is
        // established positive by the path facts. The replacement captures the request's symbol.
        unsigned resizeInstance = 0;
        int resizeKey = unknownExtent;
        if (block.guard == Guard::ResizeChild) {
            const auto& e = *p.entryRecord;
            const auto& c = *e.child;
            const auto root = current.allocations.find(e.root);
            const auto child = current.allocations.find(slot);
            const auto& field = p.ownedFields.at(slot);
            if (current.pending)
                return explain({"CR008", "child resize while a replacement is pending", block.line}, witness);
            if (root == current.allocations.end() || child == current.allocations.end() ||
                child->second.installed != std::make_tuple(root->second.incarnation, field.first, field.second) ||
                child->second.related != std::make_optional(std::make_pair(root->second.incarnation, c.cap)))
                return explain({"CR008", "resized child is not the receiver's installed, related child", block.line}, witness);
            const auto held = root->second.symbols.find(c.cap);
            if (current.extents[block.extent] == unknownExtent || held == root->second.symbols.end() ||
                root->second.cells.count(c.cap) || static_cast<int>(held->second) != current.extents[block.extent])
                return explain({"CR008", "old extent is not the child's captured extent", block.line}, witness);
            const int family = state[slot] - firstAllocatorTag;
            if (family < 0 || state[slot] >= firstParkedTag ||
                designated(current, block.allocator) != std::optional<unsigned>(static_cast<unsigned>(family)))
                return explain({"CR006", "child resize requires the allocator designating the child's instance", block.line}, witness);
            if (!vacant(state[destination]) || borrowed(state, slot) || borrowed(state, destination))
                return explain({"CR003", "child resize conflicts with an occupied result or live loan", block.line}, witness);
            resizeInstance = static_cast<unsigned>(family);
            resizeKey = current.extents[block.request];
            const auto rk = operandRow(p, current, {true, block.request});
            const auto goal = rk ? rowSub(rowConst(p, 1), *rk) : std::nullopt;
            if (resizeKey == unknownExtent || !goal || !pathEntails(p, current, *goal))
                return explain({"CR008", "requested extent not established positive", block.line}, witness);
        }
        // A sized acquisition captures the instance named by its operand. In the
        // instance profile the preceding allocator_require has checked that the
        // evaluated descriptor designates exactly this instance on this path.
        const unsigned acquiring = block.allocator;
        // A sized acquisition through a scalar local captures the immutable symbol the
        // local denotes now: an extent literal or an input token, whose current range
        // must lie in [1, 2^bits - 1].
        int acquiredKey = static_cast<int>(block.extent);
        if (block.guard == Guard::TryAllocSized && p.slots[block.extent].kind == Kind::Extent) {
            acquiredKey = extentValue(p, current, block.extent);
            const auto bytes = literalBytes(p, acquiredKey);
            const auto range = current.ranges.find(static_cast<unsigned>(acquiredKey));
            if (acquiredKey == unknownExtent)
                return explain({"CR001", "acquisition size is an unassigned value", block.line}, witness);
            if (!(bytes && *bytes > 0) && !(range != current.ranges.end() && range->second.first > 0))
                return explain({"CR008", "acquisition size may be zero", block.line}, witness);
        }
        // A comparison of target-width unsigned operands: each edge is taken only when
        // feasible, and refines the range of a compared input token.
        std::array<std::optional<std::pair<unsigned,std::pair<std::uint64_t,std::uint64_t>>>,2> refined{};
        std::array<bool,2> feasible{true,true};
        std::array<std::vector<Row>,2> edgeFacts{};  // M2c: the path facts each outcome adds
        if (block.guard == Guard::Compare && p.factsSlot) {
            // A record provider's comparison (M2c): two constants have their one outcome; otherwise
            // both outcomes, each adding its comparison fact (Lean providerCompare).
            const auto& c = *block.compare;
            const auto l = operandRow(p, current, {c.left.slot, c.left.value});
            const auto r = operandRow(p, current, {c.right.slot, c.right.value});
            if (!l || !r) return explain({"CR001", "comparison of an unassigned value", block.line}, witness);
            if (constTail(*l) && constTail(*r)) {
                const __int128 a = (*l)[0], b = (*r)[0];
                if (a < 0 || b < 0 || a > sizeMax(p) || b > sizeMax(p))
                    return explain({"CR900", "comparison constant outside its type", block.line}, witness);
                const auto& op = c.op;
                const bool truth = op == "gt" ? a > b : op == "ge" ? a >= b : op == "lt" ? a < b :
                                   op == "le" ? a <= b : op == "eq" ? a == b : a != b;
                feasible = {truth, !truth};
            } else {
                const auto yes = compareRows(p, c.op, *l, *r), no = compareRows(p, negateCmp(c.op), *l, *r);
                if (!yes || !no)
                    return explain({"CR008", "comparison outside the verifier's bounds", block.line}, witness);
                edgeFacts[0] = *yes;
                edgeFacts[1] = *no;
            }
        } else if (block.guard == Guard::Compare) {
            const auto& c = *block.compare;
            struct Operand { bool token; unsigned symbol; std::uint64_t lo, hi; };
            auto resolve = [&](const CompareOperand& o, Operand& out) -> bool {
                if (!o.slot) { out = {false, 0, o.value, o.value}; return true; }
                const int value = current.extents[o.value];
                if (value == unknownExtent) return false;
                if (const auto bytes = literalBytes(p, value)) { out = {false, 0, *bytes, *bytes}; return true; }
                const auto range = current.ranges.find(static_cast<unsigned>(value));
                if (range == current.ranges.end()) return false;
                out = {true, static_cast<unsigned>(value), range->second.first, range->second.second};
                return true;
            };
            Operand l{}, r{};
            if (!resolve(c.left, l) || !resolve(c.right, r))
                return explain({"CR001", "comparison of an unassigned value", block.line}, witness);
            if (l.token && r.token && l.symbol != r.symbol)
                return explain({"CR900", "comparison of two independent input tokens", block.line}, witness);
            // Normalise to `token OP constant` (or two constants, or one token twice).
            std::string op = c.op;
            if (!l.token && r.token) {
                std::swap(l, r);
                op = op == "gt" ? "lt" : op == "lt" ? "gt" : op == "ge" ? "le" : op == "le" ? "ge" : op;
            }
            auto holds = [&](std::uint64_t a, std::uint64_t b) {
                return op == "gt" ? a > b : op == "ge" ? a >= b : op == "lt" ? a < b :
                       op == "le" ? a <= b : op == "eq" ? a == b : a != b;
            };
            if (!l.token) {
                const bool truth = holds(l.lo, r.lo);
                feasible = {truth, !truth};
            } else if (r.token) {
                const bool truth = holds(0, 0); // the same token on both sides
                feasible = {truth, !truth};
            } else {
                const auto k = r.lo;
                using Range = std::pair<std::uint64_t,std::uint64_t>;
                auto clip = [](std::uint64_t lo, std::uint64_t hi) -> std::optional<Range> {
                    if (lo > hi) return std::nullopt; return Range{lo, hi}; };
                std::optional<Range> yes, no;
                const auto lo = l.lo, hi = l.hi;
                if (op == "gt") { yes = k == UINT64_MAX ? std::nullopt : clip(std::max(lo, k + 1), hi); no = clip(lo, std::min(hi, k)); }
                else if (op == "ge") { yes = clip(std::max(lo, k), hi); no = k == 0 ? std::nullopt : clip(lo, std::min(hi, k - 1)); }
                else if (op == "lt") { yes = k == 0 ? std::nullopt : clip(lo, std::min(hi, k - 1)); no = clip(std::max(lo, k), hi); }
                else if (op == "le") { yes = clip(lo, std::min(hi, k)); no = k == UINT64_MAX ? std::nullopt : clip(std::max(lo, k + 1), hi); }
                else {
                    // Equality pins the token; disequality removes k only when it is an endpoint.
                    const auto same = (lo <= k && k <= hi) ? std::optional<Range>(Range{k, k}) : std::nullopt;
                    const auto other = (lo == k && hi == k) ? std::nullopt :
                        lo == k ? std::optional<Range>(Range{lo + 1, hi}) :
                        hi == k ? std::optional<Range>(Range{lo, hi - 1}) : std::optional<Range>(Range{lo, hi});
                    if (op == "eq") { yes = same; no = other; } else { yes = other; no = same; }
                }
                feasible = {yes.has_value(), no.has_value()};
                if (yes) refined[0] = std::make_pair(l.symbol, *yes);
                if (no) refined[1] = std::make_pair(l.symbol, *no);
            }
        }
        if (block.guard == Guard::Dispatch) {
            // L3b: one successor per provider outcome class and conditional-relation assignment.
            std::vector<Item> outs;
            auto r = dispatchStep(p, current, block, outs);
            if (!r.code.empty()) { r.line = block.line; return explain(std::move(r), witness); }
            for (auto& next : outs) {
                const unsigned target = next.first;
                if (!seen.emplace(next, witnesses.size()).second) continue;
                witnesses.push_back({target, witness});
                if (seen.size() > maxStates) return {"CR901", "reachable state limit exceeded"};
                queue.push_back(std::move(next));
            }
            continue;
        }
        std::optional<unsigned> selected;
        if (block.valueCondition) {
            const auto site = *block.valueCondition;
            auto value = current.definitions.find({site.block,site.instruction});
            if (value == current.definitions.end())
                return explain({"CR008","condition uses an unexecuted definition",block.line},witness);
            selected = value->second ? 0u : 1u;
        }
        for (size_t edge = 0; edge < block.successors.size(); ++edge) {
            if (selected && *selected != edge) continue;
            unsigned target = block.successors[edge];
            if (block.guard == Guard::Present &&
                ((state[slot] != knownNull) != (edge == 0))) continue;
            if (block.guard == Guard::Compare && !feasible[edge]) continue;
            Item next{target, current};
            if (block.guard == Guard::Compare && refined[edge])
                next.second.ranges[refined[edge]->first] = refined[edge]->second;
            if (block.guard == Guard::Compare)
                next.second.facts.insert(next.second.facts.end(), edgeFacts[edge].begin(), edgeFacts[edge].end());
            if (block.guard == Guard::Replace) {
                next.second.allocations.erase(destination);
                if (edge == 0) {
                    next.second.allocations.erase(slot);
                    retireViews(next.second.bindings, slot);
                    next.second.bindings[destination] = state[slot];
                    next.second.extents[destination] = extentValue(p, current, block.extent);
                    next.second.bindings[slot] = empty;
                    next.second.extents[slot] = unknownExtent;
                } else {
                    next.second.bindings[destination] = knownNull;
                    next.second.extents[destination] = unknownExtent;
                }
            }
            if (block.guard == Guard::Resize) {
                auto& out = next.second;
                const bool live = state[slot] != knownNull;
                out.allocations.erase(destination);
                if (live && (edge == 0 || block.resizeFailure == ResizeFailure::Consume)) {
                    out.allocations.erase(slot);
                    retireViews(out.bindings,slot);
                    out.bindings[slot] = empty;
                    out.extents[slot] = unknownExtent;
                    out.prefixes[slot].reset();
                }
                if (edge == 0) {
                    const auto size = *literalBytes(p,static_cast<int>(block.extent));
                    out.bindings[destination] = allocatorTag(block.allocator);
                    out.extents[destination] = static_cast<int>(block.extent);
                    out.prefixes[destination] = live ? std::min(*current.prefixes[slot],size) : 0;
                } else {
                    out.bindings[destination] = knownNull;
                    out.extents[destination] = unknownExtent;
                    out.prefixes[destination].reset();
                }
            }
            if (block.guard == Guard::ResizeChild) {
                auto& out = next.second;
                if (edge == 0) {
                    const auto root = current.allocations.at(p.entryRecord->root).incarnation;
                    const auto retired = current.allocations.at(slot).incarnation;
                    out.allocations.erase(slot);
                    retireViews(out.bindings, slot);
                    out.bindings[slot] = empty;
                    out.extents[slot] = unknownExtent;
                    out.prefixes[slot].reset();
                    AllocationRecord record{resizeInstance, 0, std::nullopt, {}};
                    record.entryExtent = true;  // the captured extent is the request's symbol
                    record.captured = static_cast<unsigned>(resizeKey);
                    // M4: under R5 the replacement inherits the child's prefix evidence; otherwise none.
                    if (p.entryRecord->prefixPreserved) record.prefixBounds = current.allocations.at(slot).prefixBounds;
                    record.incarnation = out.nextIncarnation++;
                    out.pending = PendingReplacement{root, slot, retired, record.incarnation, resizeInstance};
                    out.allocations[destination] = std::move(record);
                    out.bindings[destination] = allocatorTag(resizeInstance);
                    out.extents[destination] = resizeKey;
                    out.prefixes[destination] = 0;
                } else {
                    out.bindings[destination] = knownNull;
                    out.extents[destination] = unknownExtent;
                    out.prefixes[destination].reset();
                }
            }
            if (creates) {
                next.second.allocations.erase(slot);
                const int success = block.guard == Guard::TryAlloc ? owning : allocatorTag(acquiring);
                if (block.guard == Guard::TryAllocSized && edge == 0) {
                    next.second.extents[slot] = acquiredKey;
                    next.second.prefixes[slot] = 0;
                }
                next.second.bindings[slot] = edge == 0 ? success : knownNull;
            }
            if (edge == 0 && (block.guard == Guard::TryAllocSized || block.guard == Guard::Resize)) {
                const int key = block.guard == Guard::TryAllocSized ? acquiredKey : static_cast<int>(block.extent);
                const auto bytes = literalBytes(p,key);
                const bool token = block.guard == Guard::TryAllocSized && !bytes && current.ranges.count(static_cast<unsigned>(key));
                const auto alignment = p.allocatorAlignments.find(acquiring);
                if (bytes || token) {
                    AllocationRecord record{acquiring,bytes ? *bytes : 0,alignment == p.allocatorAlignments.end() ?
                        std::nullopt : std::optional<unsigned>(alignment->second),{}};
                    if (token) record.token = static_cast<unsigned>(key);
                    record.scalarLocal = block.guard == Guard::TryAllocSized && p.slots[block.extent].kind == Kind::Extent;
                    if (projected) record.incarnation = next.second.nextIncarnation++;
                    if (block.allocationField) {
                        const auto& f = *block.allocationField;
                        record.installed = {current.allocations.at(f.receiver).incarnation,f.record,f.member};
                    }
                    next.second.allocations.emplace(creates ? slot : destination,std::move(record));
                }
            }
            if (!seen.emplace(next,witnesses.size()).second) continue;
            witnesses.push_back({target,witness});
            if (seen.size() > maxStates) return {"CR901", "reachable state limit exceeded"};
            queue.push_back(std::move(next));
        }
    }
    if (witness) {
        std::ostringstream out;
        out << "crust-witness 1\n";
        writeProjection(out, p);
        for (const auto& claim : p.metadataResults)
            out << "metadata_result " << claim.slot << ' ' << claim.symbol << '\n';
        for (const auto& binding : p.indices)
            out << "view_index " << binding.view << ' ' << binding.metadata << '\n';
        for (const auto& request : p.resizeSizes)
            out << "resize_size " << request.block << ' ' << request.metadata << '\n';
        for (const auto& claim : p.initializedThrough)
            out << "initialized_through " << claim.owner << ' ' << claim.metadata << '\n';
        for (const auto& range : p.ranges) {
            // Program validation established that this endpoint fits sizeBits.
            out << "arith_window " << range.view << ' ' << p.sizeBits << ' '
                << range.offset << ' ' << range.length << ' ' << range.offset + range.length << '\n';
        }
        for (unsigned pc = 0; pc < p.blocks.size(); ++pc) {
            const auto& b = p.blocks[pc];
            if (b.guard == Guard::Resize)
                out << "resize_effect " << pc << ' ' << b.slot << ' ' << b.destination << ' ' << b.allocator
                    << ' ' << b.extent << (b.resizeFailure == ResizeFailure::Consume ? " consume " : " preserve ")
                    << b.successors[0] << ' ' << b.successors[1] << '\n';
        }
        for (const auto& entry : seen) {
            out << "at " << entry.first.first;
            const auto& current = entry.first.second;
            for (unsigned slot = 0; slot < current.bindings.size(); ++slot) {
                const int value = current.bindings[slot];
                const int extent = current.extents[slot];
                out << ' ';
                if (p.slots[slot].kind == Kind::View && value != empty) {
                    const auto& r = viewRange(p, slot);
                    const bool parked = value >= firstParkedTag;
                    const int owner = parked ? value - firstParkedTag : (value < 0 ? -value : value) - 2;
                    out << (parked ? (r.exclusive ? 'Q' : 'P') : (r.exclusive ? 'X' : 'S'))
                        << owner << ':' << r.offset << ':' << r.length;
                    continue;
                }
                if (p.slots[slot].kind == Kind::Extent && extent != unknownExtent) {
                    out << 'v' << extent;
                    continue;
                }
                if (value == empty) out << '-';
                else if (value == knownNull) out << 'n';
                else if (value == owning) out << 'o';
                else if (value >= firstAllocatorTag) out << 'a' << value - firstAllocatorTag;
                else if (value > 0) out << 's' << value - 2;
                else out << 'x' << -value - 2;
                if (extent != unknownExtent) out << ':' << extent;
                if (current.prefixes[slot]) out << ':' << *current.prefixes[slot];
            }
            out << '\n';
        }
        *witness = out.str();
    }
    return {};
}

// A caller-owned place is already present. No allocator, allocation record,
// aggregate or child is constructed. Only borrow/read/end can be decoded.
bool checkLoanGraph(const std::string& wire) {
    std::istringstream input(wire);
    std::string tag, mode, type;
    unsigned bytes, align, member, offset, fallback;
    if (!(input >> tag >> mode >> type >> bytes >> align >> member >> offset >> fallback) ||
        (mode != "shared" && mode != "exclusive") || !bytes || bytes > 65536 ||
        !align || align > 16 || (align & (align-1)) || bytes % align) return false;
    const bool read = type != "void";
    const unsigned width = type == "i32" ? 4 : 8;
    if (read ? (mode != "shared" || (type != "i32" && type != "u64") ||
                member > offset || align < width || offset % width || offset > bytes ||
                width > bytes-offset || fallback > 2147483647u)
             : (member || offset || fallback)) return false;
    std::ostringstream canonical;
    canonical << "loan1 " << mode << ' ' << type << ' ' << bytes << ' ' << align << ' '
              << member << ' ' << offset << ' ' << fallback << "\nborrow 0 1 "
              << (read ? "read nz reread else checked_int" : "skip") << " finish 1 frame 0\n";
    if (wire != canonical.str()) return false;
    Program p{};
    p.slots = {{"caller",Kind::Owner},{"receiver",Kind::Loan}};
    auto state = entryState(p);
    state.bindings[0] = owning;
    const auto entry = state.bindings;
    if (!step(p,{mode == "shared" ? Op::Shared : Op::Exclusive,0,1},state).code.empty())
        return false;
    // The test always reads. The true edge repeats the same stable read.
    if (read && !step(p,{Op::Read,1},state).code.empty()) return false;
    auto nonzero = state;
    if (read && (!step(p,{Op::Read,1},nonzero).code.empty() ||
                 !step(p,{Op::End,1},nonzero).code.empty() || nonzero.bindings != entry)) return false;
    return step(p,{Op::End,1},state).code.empty() && state.bindings == entry;
}

// Canonical projected provider and one uninterrupted owner transfer.
// The binding and two source traversals must independently establish
// these operations. The checker has no source or function identifiers.
bool checkGrowthGraph(const std::string& wire) {
    std::istringstream input(wire);
    std::string line, signature, read;
    auto match = [&](const char* expected) {
        return std::getline(input,line) && !input.eof() && line == expected;
    };
    if (!match("loan2 exclusive u64 rank4 i32 root576 align8 config0 child216 len224 cap232 allocator456") ||
        !match("requires live aligned exclusive stable separate descriptor ops ctx unique optional empty-zero live-nonnegative initialized-prefix R5") ||
        !match("project initialized-pointer live aligned stable compatible shared initialized u64") ||
        !std::getline(input,signature) || !std::getline(input,read) ||
        signature.rfind("loan1 shared u64 ",0) != 0 || !checkLoanGraph(signature+"\n"+read+"\n") ||
        !match("checked remaining MAX-len additional>remaining fail") ||
        !match("checked needed len+additional needed>query fail needed<=cap unchanged") ||
        !match("cap? unsigned-double-mod64 :4096 raise needed clamp query reread request>MAX/2 fail") ||
        !match("null? acquire 2 3 7 :resize 1 2 3 11 7 failure unchanged -1") ||
        !match("success exclusive 2 put 0 0 2 1 store 0 2 6 finish") ||
        !match("return 0 current monotone enough length same prefix R5 frame no-export") ||
        input.peek()!=std::char_traits<char>::eof()) return false;

    // Project the unsigned growth arm. The guarded addition establishes
    // n = len+additional, cap < n <= limit. For any residue r (including
    // wrap), d = min(max(r,n),limit) >= n. The last guard gives d <=
    // MAX/2, hence cap < MAX/2 here. No wrap claim on the rejecting arm.
    Program p{};
    p.slots = {{"root",Kind::Owner},{"child",Kind::Owner},{"temp",Kind::Owner},
      {"instance",Kind::Allocator},{"length",Kind::Symbol},{"capacity",Kind::Symbol},
      {"request",Kind::Symbol},{"amount",Kind::Extent},{"size",Kind::Symbol},
      {"facts",Kind::Facts},{"input",Kind::Symbol},{"arg",Kind::Extent}};
    p.sizeBits = 64;
    p.allocatorInstances.insert(3);
    p.ownedFields[1] = {0,0};
    p.ownedExtents[1] = {0,2};
    p.integerRecord = IntegerRecordLayout{};
    p.integerRecord->bytes = 576;
    p.integerRecord->alignment = 8;
    p.inputValues.push_back({1,11,10});
    p.receiver = ReceiverMode::Exclusive;
    for (unsigned arm=0; arm<3; ++arm) {
        const bool present = arm!=0;
        EntryRecord entry{0,3,8,8};
        entry.scalars = {{1,4},{2,5}};
        entry.initialized = 1;
        entry.descriptor = {{3,3}};
        if (present) entry.child = EntryChild{1,2,true};
        p.entryRecord = entry;
        auto initial = entryState(p);
        if (!present) initial.bindings[1]=knownNull;
        if (arm!=2) initial.ranges[4]=initial.ranges[5]={0,0};
        else initial.ranges[5].first=1;
        // Incoming owner identity cannot be used to infer positive extent.
        if (present != bool(initial.allocations.count(1)) ||
            (initial.ranges.at(5).first>0)!=(arm==2) ||
            designated(initial,3)!=3 || !vacant(initial.bindings[2]) ||
            borrowed(initial.bindings,0) || borrowed(initial.bindings,1)) return false;
        const auto root=initial.allocations.at(0).incarnation;
        if (present) {
            const auto& prior=initial.allocations.at(1);
            if (prior.allocator!=3 || !prior.entryExtent ||
                prior.installed!=std::make_tuple(root,0u,0u) ||
                prior.related!=std::make_pair(root,2u) ||
                prior.prefixBounds!=std::vector<unsigned>{4}) return false;
        }
        // Failure has no field writes. The local receives NULL.
        auto failed=initial;
        failed.bindings[2]=knownNull;
        if (failed.allocations<initial.allocations || initial.allocations<failed.allocations ||
            failed.extents!=initial.extents || failed.pending) return false;

        auto state=initial;
        state.ranges[6]={1,UINT64_MAX/2};
        state.extents[7]=6;
        AllocationRecord fresh{3,0,8,{}};
        fresh.incarnation=state.nextIncarnation++;
        fresh.scalarLocal=true;
        fresh.token=6;
        fresh.captured=6;
        if (present) {
            const auto& old=state.allocations.at(1);
            if (old.incarnation==fresh.incarnation) return false;
            state.pending=PendingReplacement{root,1,old.incarnation,fresh.incarnation,3};
            fresh.prefixBounds=old.prefixBounds;
            state.allocations.erase(1);
            state.bindings[1]=empty;
            state.prefixes[1].reset();
        }
        if (!vacant(state.bindings[1]) || state.allocations.count(1) ||
            !state.allocations.emplace(2,fresh).second) return false;
        state.bindings[2]=allocatorTag(3);
        state.extents[2]=6;
        state.prefixes[2]=0;
        if (borrowed(state.bindings,2) || state.allocations.size()!=2 ||
            !step(p,{Op::Move,2,1},state).code.empty() || !state.allocations.count(1) ||
            state.allocations.count(2) || state.bindings[2]!=empty) return false;
        auto& installed=state.allocations.at(1);
        if (installed.incarnation!=fresh.incarnation || installed.allocator!=3 ||
            installed.alignment!=8 || installed.token!=6 || state.extents[1]!=6 ||
            state.bindings[1]!=allocatorTag(3)) return false;
        if (!present) {
            // Fusion with a direct destination is legal only for the
            // just-checked empty slot and this exact consecutive pair.
            if (state.pending || installed.installed || installed.related ||
                installed.prefixBounds || state.ranges.at(4).second!=0) return false;
            installed.installed=std::make_tuple(root,0u,0u);
            installed.prefixBounds=std::vector<unsigned>{4};
        }
        Instruction write{Op::StoreValue,0,7};
        write.projection=IntProjection{0,2,64,232*8,"unsigned long"};
        if (!step(p,write,state).code.empty() || state.pending ||
            state.allocations.size()!=2 || installed.installed!=std::make_tuple(root,0u,0u) ||
            installed.related!=std::make_pair(root,2u) ||
            installed.prefixBounds!=(present ? std::vector<unsigned>{4,6} : std::vector<unsigned>{4}) ||
            state.allocations.at(0).incarnation!=root || state.allocations.at(0).symbols.at(1)!=4 ||
            state.allocations.at(0).symbols.at(2)!=6 || state.allocations.at(0).descriptors.at(3)!=3)
            return false;
    }
    return true;
}

Result verifyOwnership(const Program& p) {
    return analyze(p, nullptr);
}

// L3d (Lean nullRootStarts): the null alternative of a nullable entry root. The root is null; no
// allocation, loan, evidence or interface is premised; the scalar inputs and entry symbols range as for
// the live alternative. Nothing is established by it.
State nullRootState(const Program& p) {
    State initial{Bindings(p.slots.size(), empty), std::vector<int>(p.slots.size(), unknownExtent),
                  std::vector<std::optional<std::uint64_t>>(p.slots.size())};
    if (!p.allocatorInstances.empty())
        for (unsigned slot = 0; slot < p.slots.size(); ++slot)
            if (p.slots[slot].kind == Kind::Allocator && !p.allocatorInstances.count(slot))
                initial.designations[slot] = std::nullopt;
    const auto& e = *p.entryRecord;
    const std::uint64_t top = p.sizeBits >= 64 ? UINT64_MAX : (std::uint64_t{1} << p.sizeBits) - 1;
    for (const auto& sc : e.scalars) initial.ranges[sc.symbol] = {0, top};
    for (const auto& [ordinal, local, symbol] : p.inputValues) {
        initial.ranges[symbol] = {0, top};
        if (local < initial.extents.size()) initial.extents[local] = static_cast<int>(symbol);
    }
    initial.bindings[e.root] = knownNull;
    return initial;
}

Result verify(const Program& p, std::optional<std::int64_t> expected) {
    if (p.scalars) return {"CR902", "typed numerical obligations require independent replay"};
    auto live = analyze(p,nullptr,expected);
    if (!live.code.empty() || !p.entryRootNullable || !p.entryRecord) return live;
    // L3d: the null alternative, checked separately: every return leaves nothing live.
    const std::vector<State> null{nullRootState(p)};
    return analyze(p,nullptr,expected,&null,nullptr,true);
}

Result verifyWithWitness(const Program& p, std::string& witness) {
    witness.clear();
    if (std::any_of(p.slots.begin(), p.slots.end(), [](const Slot& s) {
        return s.kind == Kind::Region || s.kind == Kind::Child;
    })) return {"CR900", "schema outside typed resource witness profile"};
    return analyze(p, &witness);
}

// ---------------------------------------------------------------- composition
//
// Checked provider composition (the native counterpart of the Lean section
// `Composition`): every successful exit of an exported-record construction is
// captured before its export, transported into a consumed-record provider's slot
// and declaration space, and the provider is analysed from the transported state.
// No transition is added; the consumer runs the existing analysis.
namespace {
bool sameKind(const RecordMember& a, const RecordMember& b) { return a.type == b.type && a.bits == b.bits; }

// The ordinal of the member at the same offset with the same kind in another layout.
std::optional<unsigned> ordinalAt(const IntegerRecordLayout& src, const IntegerRecordLayout& dst, unsigned i) {
    if (i >= src.members.size()) return {};
    for (unsigned j = 0; j < dst.members.size(); ++j)
        if (dst.members[j].offset == src.members[i].offset && sameKind(dst.members[j], src.members[i])) return j;
    return {};
}
std::optional<unsigned> memberOffset(const IntegerRecordLayout& l, unsigned m) {
    if (m < l.members.size()) return l.members[m].offset;
    return {};
}
std::optional<unsigned> ownedOffset(const Program& p, unsigned slot) {
    const auto f = p.ownedFields.find(slot);
    if (f == p.ownedFields.end() || !p.integerRecord) return {};
    return memberOffset(*p.integerRecord, f->second.second);
}

// Lean `exitMatchesEntry`.
bool exitMatchesEntry(const Program& p, const Program& c) {
    if (!p.exitRecord || !p.integerRecord || !c.entryRecord || !c.integerRecord) return false;
    const auto &e = *p.exitRecord; const auto &e2 = *c.entryRecord;
    const auto &lf = *p.integerRecord; const auto &lc = *c.integerRecord;
    if (lf.bytes != lc.bytes || lf.alignment != lc.alignment || e2.alignment == 0 || e.alignment % e2.alignment) return false;
    for (const auto& m : lc.members)
        if (std::none_of(lf.members.begin(), lf.members.end(),
                         [&](const RecordMember& x) { return x.offset == m.offset && sameKind(x, m); })) return false;
    if (e2.descriptor) {
        if (!e.descriptor) return false;
        const auto a = memberOffset(lf, e.descriptor->first);
        if (!a || a != memberOffset(lc, e2.descriptor->first)) return false;
    }
    if (!e2.child) return !e.child;
    if (!e.child) return false;
    const auto a = memberOffset(lf, e.child->second);
    const auto o = ownedOffset(p, e.child->first);
    return a && a == memberOffset(lc, e2.child->cap) && o && o == ownedOffset(c, e2.child->slot);
}

// Lean `consumerProfile`: the consumer operations composition admits. Anything
// else, including any operation added later, is outside the profile.
bool consumerProfile(const Program& c) {
    if (!c.voidResult || !c.entryRecord) return false;
    for (const auto& b : c.blocks) {
        for (const auto& i : b.instructions)
            if (i.op != Op::Shared && i.op != Op::End && i.op != Op::LoadDescriptor && i.op != Op::DefineInt &&
                i.op != Op::NotEqualInt && i.op != Op::ReleaseSized) return false;
        const bool plain = b.guard == Guard::None && !b.unreachable && !b.scalarBranch && !b.valueCondition &&
                           std::holds_alternative<std::monostate>(b.scalarReturn);
        if (b.guard != Guard::Present && !plain) return false;
    }
    return true;
}

// Extent evidence as the Lean reference records it: concrete for a sized
// acquisition named directly by an extent literal; none for an acquisition through
// a scalar local (token or literal) and for a premised entry child.
bool concreteEvidence(const AllocationRecord& a) { return !a.token && !a.entryExtent && !a.scalarLocal; }

bool hasObject(const AllocationRecord& a) {
    return !a.pointers.empty() || !a.descriptors.empty() || !a.symbols.empty() || !a.functions.empty() ||
           std::any_of(a.cells.begin(), a.cells.end(), [](const auto& c) { return c.first.has_value(); });
}

// Canonical state in the representation shared with the Lean runner
// (`compose-exits`): bindings by slot; live allocations by slot, with identities
// named by the slot holding them; evidence as the Lean reference has it.
std::string canonical(const Program& p, const State& s, unsigned slotCount) {
    std::ostringstream o;
    auto slotOf = [&](unsigned incarnation) -> long {
        for (const auto& [slot, a] : s.allocations) if (a.incarnation == incarnation) return slot;
        return -1;
    };
    o << "{\"slots\":[";
    for (unsigned i = 0; i < slotCount; ++i) {
        if (i) o << ',';
        const int b = i < s.bindings.size() ? s.bindings[i] : empty;
        const Kind kind = i < p.slots.size() ? p.slots[i].kind : Kind::Symbol;
        std::string text = "other";
        if (kind == Kind::Allocator) {
            const auto d = s.designations.find(i);
            text = d == s.designations.end() ? "-" : d->second ? "designates:" + std::to_string(*d->second) : "n";
        } else if (kind == Kind::Symbol) {
            const auto r = s.ranges.find(i);
            text = r == s.ranges.end() ? "-" : "range:" + std::to_string(r->second.first) + ":" + std::to_string(r->second.second);
        } else if (kind == Kind::Extent) {
            text = i < s.extents.size() && s.extents[i] != unknownExtent ? "value:" + std::to_string(s.extents[i]) : "-";
        } else if (kind == Kind::Facts) {
            // Lean canonBinding `.facts`: the path facts, canonical rows sorted.
            if (p.factsSlot == i) {
                std::vector<std::string> rows;
                for (const auto& r : s.facts) rows.push_back(canonRow(r));
                std::sort(rows.begin(), rows.end());
                text = "facts:";
                for (size_t k = 0; k < rows.size(); ++k) text += (k ? ";" : "") + rows[k];
            } else text = "-";
        } else if (b == empty) text = "-";
        else if (b == knownNull) text = "n";
        else if (b >= firstAllocatorTag && b < firstParkedTag) {
            const unsigned a = static_cast<unsigned>(b - firstAllocatorTag);
            if (i < s.extents.size() && s.extents[i] != unknownExtent && i < s.prefixes.size() && s.prefixes[i])
                text = "bytes:" + std::to_string(a) + ":" + std::to_string(s.extents[i]) + ":" + std::to_string(*s.prefixes[i]);
            else text = "owner:" + std::to_string(a);
        } else if (b == owning) text = "owner:-";
        o << '"' << text << '"';
    }
    o << "],\"live\":[";
    bool first = true;
    for (const auto& [slot, a] : s.allocations) {
        if (!first) o << ',';
        first = false;
        o << "{\"slot\":" << slot << ",\"evidence\":";
        if (concreteEvidence(a))
            o << "{\"a\":" << a.allocator << ",\"x\":" << a.extent << ",\"g\":"
              << (a.alignment ? std::to_string(*a.alignment) : std::string("null")) << '}';
        else o << "null";
        o << ",\"cells\":";
        const unsigned members = p.integerRecord ? static_cast<unsigned>(p.integerRecord->members.size()) : 0;
        if (!hasObject(a)) o << "null";
        else {
            o << '[';
            for (unsigned m = 0; m < members; ++m) {
                if (m) o << ',';
                if (auto c = a.cells.find(m); c != a.cells.end()) o << "\"int:" << c->second << '"';
                else if (auto q = a.pointers.find(m); q != a.pointers.end()) o << (q->second ? "\"ptr:nonnull\"" : "\"ptr:null\"");
                else if (auto d = a.descriptors.find(m); d != a.descriptors.end()) o << "\"desc:" << d->second << '"';
                else if (auto y = a.symbols.find(m); y != a.symbols.end()) o << "\"sym:" << y->second << '"';
                else if (auto f = a.functions.find(m); f != a.functions.end()) o << "\"fn:" << f->second << '"';
                else o << "null";
            }
            o << ']';
        }
        o << ",\"installed\":";
        if (a.installed) o << '[' << slotOf(std::get<0>(*a.installed)) << ',' << std::get<1>(*a.installed) << ','
                            << std::get<2>(*a.installed) << ']';
        else o << "null";
        o << ",\"related\":";
        if (a.related) o << '[' << slotOf(a.related->first) << ',' << a.related->second << ']';
        else o << "null";
        o << ",\"native\":{\"x\":" << a.extent << ",\"token\":" << (a.token ? std::to_string(*a.token) : std::string("null"))
          << ",\"scalar_local\":" << (a.scalarLocal ? "true" : "false") << ",\"entry_extent\":"
          << (a.entryExtent ? "true" : "false") << ",\"incarnation\":" << a.incarnation << "}}";
    }
    o << "]}";
    return o.str();
}

std::string quoted(const std::string& text) {
    std::string out = "\"";
    for (char ch : text) {
        if (ch == '"' || ch == '\\') out += '\\';
        if (ch == '\n') { out += "\\n"; continue; }
        out += ch;
    }
    return out + '"';
}

// Lean `transportExit`: the producer's actual exit state `f` (immediately before
// its export) in the consumer's slot space `ce` (the consumer's slots followed by
// one slot per producer slot). On refusal the reason is returned instead.
std::variant<State, std::string> transport(const Program& p, const Program& c, const Program& ce, const State& f) {
    const auto& e = *p.exitRecord; const auto& e2 = *c.entryRecord;
    const auto& lf = *p.integerRecord; const auto& lc = *c.integerRecord;
    if (!e.child || !e2.child) return std::string("exit or entry declares no owned child");
    const unsigned cs = e.child->first, cap = e.child->second;
    const auto& ch = *e2.child;
    const unsigned base = static_cast<unsigned>(c.slots.size());
    auto sigma = [&](unsigned k) -> std::optional<unsigned> {
        if (k == e.root) return e2.root;
        if (k == e.instance) return e2.instance;
        if (k == e.key) return e2.key;
        if (k == cs) return ch.slot;
        if (k < p.slots.size() && p.slots[k].kind == Kind::Symbol) return base + k;
        return {};
    };
    const auto root = f.allocations.find(e.root), child = f.allocations.find(cs);
    const auto projC = c.ownedFields.find(ch.slot);
    if (root == f.allocations.end() || child == f.allocations.end()) return std::string("record or child not live");
    if (projC == c.ownedFields.end()) return std::string("consumer child has no owned projection");
    // Owners: an allocator-tagged binding, sized (bytes) or not; nothing else.
    struct Owner { unsigned allocator; int key; std::optional<std::uint64_t> prefix; };
    auto owner = [&](unsigned slot) -> std::optional<Owner> {
        const int b = f.bindings[slot];
        if (b < firstAllocatorTag || b >= firstParkedTag) return {};
        const auto a = sigma(static_cast<unsigned>(b - firstAllocatorTag));
        if (!a) return {};
        if (f.extents[slot] != unknownExtent && f.prefixes[slot]) {
            const auto k = sigma(static_cast<unsigned>(f.extents[slot]));
            if (!k) return {};
            return Owner{*a, static_cast<int>(*k), f.prefixes[slot]};
        }
        return Owner{*a, unknownExtent, std::nullopt};
    };
    const auto rootB = owner(e.root), childB = owner(cs);
    if (!rootB || !childB) return std::string("record or child binding is not a transportable owner");
    if (!concreteEvidence(root->second)) return std::string("record has no extent evidence");
    if (!hasObject(root->second)) return std::string("record has no typed object");
    const auto rootAllocator = sigma(root->second.allocator);
    if (!rootAllocator) return std::string("record evidence allocator has no image");
    if (concreteEvidence(child->second) && !sigma(child->second.allocator))
        return std::string("child evidence allocator has no image");
    // Cells re-indexed by offset onto the consumer's members.
    AllocationRecord record{*rootAllocator, root->second.extent, root->second.alignment, {}};
    record.incarnation = root->second.incarnation;
    for (unsigned j = 0; j < lc.members.size(); ++j) {
        const auto i = ordinalAt(lc, lf, j);
        if (!i) return std::string("consumer member has no producer counterpart");
        const auto& a = root->second;
        if (auto v = a.cells.find(*i); v != a.cells.end()) record.cells[j] = v->second;
        else if (auto q = a.pointers.find(*i); q != a.pointers.end()) record.pointers[j] = q->second;
        else if (auto d = a.descriptors.find(*i); d != a.descriptors.end()) {
            const auto st = sigma(d->second);
            if (!st) return std::string("descriptor storage has no image");
            record.descriptors[j] = *st;
        } else if (auto y = a.symbols.find(*i); y != a.symbols.end()) {
            const auto k = sigma(y->second);
            if (!k) return std::string("symbol cell has no image");
            record.symbols[j] = *k;
        } else if (a.functions.count(*i)) return std::string("function cell in a consumer-modelled member");
    }
    // The remaining conditions of Lean `transportExit`.
    if (!exitMatchesEntry(p, c)) return std::string("exit does not match entry");
    if (!consumerProfile(c)) return std::string("consumer outside the composed profile");
    for (unsigned i = 0; i < p.slots.size(); ++i)
        if (i != e.root && i != cs && !vacant(f.bindings[i])) return std::string("another producer binding is not vacant");
    for (const auto& [slot, a] : f.allocations)
        if (slot != e.root && slot != cs) return std::string("another allocation is live");
    if (e2.root == ch.slot || e2.root >= c.slots.size() || ch.slot >= c.slots.size())
        return std::string("entry record and child slots are not distinct consumer slots");
    if (f.designations.count(e.instance) || f.bindings[e.instance] != empty)
        return std::string("producer instance does not designate itself");
    if (!c.allocatorInstances.count(e2.instance)) return std::string("consumer instance is not declared");
    const auto& inst = child->second.installed;
    const auto& rel = child->second.related;
    if (!inst || !rel || std::get<0>(*inst) != root->second.incarnation || rel->first != root->second.incarnation ||
        std::get<1>(*inst) != lf.record || projC->second.first != lc.record ||
        ordinalAt(lf, lc, std::get<2>(*inst)) != std::optional<unsigned>(projC->second.second) ||
        ordinalAt(lf, lc, rel->second) != std::optional<unsigned>(ch.cap) || rel->second != cap)
        return std::string("child is not installed and related through the consumer's members");
    // The transported state.
    const size_t n = ce.slots.size();
    State t{Bindings(n, empty), std::vector<int>(n, unknownExtent), std::vector<std::optional<std::uint64_t>>(n)};
    t.bindings[e2.root] = allocatorTag(rootB->allocator);
    t.extents[e2.root] = rootB->key;
    t.prefixes[e2.root] = rootB->prefix;
    t.bindings[ch.slot] = allocatorTag(childB->allocator);
    t.extents[ch.slot] = childB->key;
    t.prefixes[ch.slot] = childB->prefix;
    for (const auto& [slot, range] : f.ranges)
        if (slot < p.slots.size() && p.slots[slot].kind == Kind::Symbol && slot != e.key && slot != e.root && slot != cs)
            t.ranges[base + slot] = range;
    AllocationRecord moved = child->second;
    AllocationRecord kid{*sigma(child->second.allocator), 0, moved.alignment, {}};
    kid.incarnation = moved.incarnation;
    if (concreteEvidence(moved)) kid.extent = moved.extent;          // concrete: kept exactly
    else if (moved.token) kid.token = *sigma(*moved.token);           // symbolic: an input token
    else kid.entryExtent = true;                                      // absent: only the relation
    kid.installed = std::make_tuple(record.incarnation, projC->second.first, projC->second.second);
    kid.related = std::make_pair(record.incarnation, ch.cap);
    t.allocations.emplace(e2.root, std::move(record));
    t.allocations.emplace(ch.slot, std::move(kid));
    t.nextIncarnation = f.nextIncarnation;
    return t;
}
}

// The actual state at every reached return of a borrowed-receiver provider, in the
// representation shared with the Lean runner (`borrow-exits`), with whether the
// borrowed-return check holds of it. Exploration stops at the first violation.
Result borrowExits(const Program& p, std::string& report) {
    std::ostringstream out;
    if (!p.receiver) {
        report = "{\"verdict\":\"unsupported\"}\n";
        return {"CR900", "not a borrowed-receiver provider"};
    }
    std::vector<CapturedExit> exits;
    const auto verdict = analyze(p, nullptr, {}, nullptr, &exits);
    std::set<std::string> distinct;
    for (const auto& x : exits) {
        auto line = "{\"state\":" + canonical(p, x.state, static_cast<unsigned>(p.slots.size())) + ",\"holds\":" +
                    (borrowedReturn(p, x.state, x.state.bindings).code.empty() ? "true" : "false") + "}";
        if (distinct.insert(line).second) out << line << '\n';
    }
    out << "{\"verdict\":\"" << (verdict.code.empty() ? "accepted" : verdict.code.rfind("CR9", 0) == 0 ? "unsupported" : "rejected")
        << "\"}\n";
    report = out.str();
    return verdict;
}

Result compose(const Program& p, const Program& c, std::string& report) {
    std::ostringstream out;
    if (!p.pointerResult || !consumerProfile(c) || !exitMatchesEntry(p, c)) {
        out << "{\"verdict\":\"unsupported\"}\n";
        report = out.str();
        return {"CR900", "composition outside the admitted producer, consumer or declaration profile"};
    }
    if (c.slots.size() + p.slots.size() > maxSlots) {
        out << "{\"verdict\":\"unsupported\"}\n";
        report = out.str();
        return {"CR900", "composed slot space exceeds the slot limit"};
    }
    std::vector<CapturedExit> exits;
    const auto produced = analyze(p, nullptr, {}, nullptr, &exits);
    if (!produced.code.empty()) {
        const bool unsupported = produced.code.substr(0, 3) == "CR9";
        out << "{\"producer\":\"" << (unsupported ? "unsupported" : "rejected") << "\",\"native\":"
            << quoted(produced.code + " " + produced.message) << "}\n"
            << "{\"verdict\":\"" << (unsupported ? "unsupported" : "rejected") << "\"}\n";
        report = out.str();
        return produced;
    }
    // The consumer's slots followed by one slot per producer slot (producer symbols
    // travel there, with their ranges); the producer's extent literals keep their values.
    Program ce = c;
    for (unsigned k = 0; k < p.slots.size(); ++k)
        ce.slots.push_back(Slot{"producer." + p.slots[k].name, Kind::Symbol});
    for (const auto& lit : p.literals)
        ce.literals.push_back(ExtentLiteral{static_cast<unsigned>(c.slots.size()) + lit.symbol, lit.bytes});
    std::set<std::pair<std::string, Op>> distinct;
    Result verdict;
    for (const auto& x : exits) {
        const auto producerState = canonical(p, x.state, static_cast<unsigned>(p.slots.size()));
        if (!distinct.emplace(producerState, x.op).second) continue;
        out << "{\"exit\":\"" << (x.op == Op::ExportNull ? "null" : "exported") << "\",\"producer\":" << producerState;
        if (x.op == Op::ExportNull) {
            out << ",\"transport\":\"n/a\",\"transported\":null,\"consumer\":\"n/a\"}\n";
            continue;
        }
        auto moved = transport(p, c, ce, x.state);
        if (auto* reason = std::get_if<std::string>(&moved)) {
            out << ",\"transport\":\"refused\",\"transported\":null,\"consumer\":\"n/a\",\"native\":" << quoted(*reason) << "}\n";
            if (verdict.code.empty()) verdict = {"CR008", "producer exit not transportable: " + *reason};
            continue;
        }
        const auto& t = std::get<State>(moved);
        const std::vector<State> start{t};
        const auto consumed = analyze(ce, nullptr, {}, &start, nullptr);
        out << ",\"transport\":\"accepted\",\"transported\":" << canonical(ce, t, static_cast<unsigned>(ce.slots.size()))
            << ",\"consumer\":\"" << (consumed.code.empty() ? "accepted" : "rejected") << '"';
        if (!consumed.code.empty()) {
            out << ",\"native\":" << quoted(consumed.code + " " + std::to_string(consumed.line) + " " + consumed.message);
            if (verdict.code.empty()) verdict = {consumed.code, "consumer from a transported exit: " + consumed.message, consumed.line};
        }
        out << "}\n";
    }
    out << "{\"verdict\":\"" << (verdict.code.empty() ? "accepted" : "rejected") << "\"}\n";
    report = out.str();
    return verdict;
}

// ---- Contract closure (L1): the port of Lean `section ContractClosure` and `closureExitsReport` ----
namespace {
// Lean `entryMatchesEntry`: a borrowed producer's declarations against the consumer's.
bool entryMatchesEntry(const Program& p, const Program& c) {
    if (!p.entryRecord || !p.integerRecord || !c.entryRecord || !c.integerRecord) return false;
    const auto &e = *p.entryRecord; const auto &e2 = *c.entryRecord;
    const auto &lp = *p.integerRecord; const auto &lc = *c.integerRecord;
    if (lp.bytes != lc.bytes || lp.alignment != lc.alignment || e2.alignment == 0 || e.alignment % e2.alignment) return false;
    for (const auto& m : lc.members)
        if (std::none_of(lp.members.begin(), lp.members.end(),
                         [&](const RecordMember& x) { return x.offset == m.offset && sameKind(x, m); })) return false;
    if (e2.descriptor) {
        if (!e.descriptor) return false;
        const auto a = memberOffset(lp, e.descriptor->first);
        if (!a || a != memberOffset(lc, e2.descriptor->first)) return false;
    }
    if (!e2.child) return !e.child;
    if (!e.child) return false;
    const auto a = memberOffset(lp, e.child->cap);
    const auto o = ownedOffset(p, e.child->slot);
    return a && a == memberOffset(lc, e2.child->cap) && o && o == ownedOffset(c, e2.child->slot);
}
std::optional<unsigned> producerRoot(const Program& p) {
    if (p.exitRecord) return p.exitRecord->root;
    if (p.entryRecord) return p.entryRecord->root;
    return {};
}
std::optional<unsigned> producerChild(const Program& p) {
    if (p.exitRecord) return p.exitRecord->child ? std::optional<unsigned>(p.exitRecord->child->first) : std::nullopt;
    if (p.entryRecord) return p.entryRecord->child ? std::optional<unsigned>(p.entryRecord->child->slot) : std::nullopt;
    return {};
}
// Lean `.bytes (some _) k _`: an allocator-tagged binding with a known extent key and a prefix.
std::optional<unsigned> bytesKey(const State& s, unsigned slot) {
    const int b = s.bindings[slot];
    if (b < firstAllocatorTag || b >= firstParkedTag) return {};
    if (s.extents[slot] == unknownExtent || !s.prefixes[slot]) return {};
    return static_cast<unsigned>(s.extents[slot]);
}
bool ownerBinding(const State& s, unsigned slot) {
    const int b = s.bindings[slot];
    return b >= firstAllocatorTag && b < firstParkedTag && !bytesKey(s, slot);
}
using Interface = std::pair<std::pair<unsigned,unsigned>, std::vector<std::pair<unsigned,unsigned>>>;
std::optional<Interface> entryInterfaceOf(const Program& p) {
    if (!p.interfaceTable || !p.entryInterface) return {};
    return Interface{*p.interfaceTable, *p.entryInterface};
}
// Lean `receiverInterface`: the premised entry interface, only while the receiver is live in its entry lifetime.
std::optional<Interface> receiverInterface(const Program& p, const State& f) {
    if (!p.entryRecord) return {};
    const auto live = f.allocations.find(p.entryRecord->root);
    if (live == f.allocations.end()) return {};
    const auto entry = entryState(p);
    const auto initial = entry.allocations.find(p.entryRecord->root);
    if (initial == entry.allocations.end() || live->second.incarnation != initial->second.incarnation) return {};
    return entryInterfaceOf(p);
}
// Lean `exportedInterface`: every member inside the table is a function member holding a designator, and the
// slots tile the table.
std::optional<Interface> exportedInterface(const Program& p, const State& f) {
    if (!p.interfaceTable || !p.exitRecord || !p.integerRecord) return {};
    const auto [o, n] = *p.interfaceTable;
    const auto& l = *p.integerRecord;
    const auto live = f.allocations.find(p.exitRecord->root);
    if (live == f.allocations.end() || !hasObject(live->second)) return {};
    const unsigned width = l.pointerBits / 8;
    std::vector<std::pair<unsigned,unsigned>> slots;
    unsigned inTable = 0;
    for (unsigned i = 0; i < l.members.size(); ++i) {
        const auto& m = l.members[i];
        if (!(o <= m.offset && m.offset < static_cast<std::uint64_t>(o) + n)) continue;
        ++inTable;
        const auto fn = live->second.functions.find(i);
        if (m.type == "fn" && fn != live->second.functions.end() && memberSpan(p, i)->second == width)
            slots.emplace_back(m.offset, static_cast<unsigned>(fn->second));
    }
    if (slots.size() != inTable || width == 0 || static_cast<std::uint64_t>(slots.size()) * width != n) return {};
    for (size_t k = 0; k < slots.size(); ++k) if (slots[k].first != o + k * width) return {};
    return Interface{*p.interfaceTable, slots};
}
struct Closure {
    const Program& p; const Program& c; const State& f;
    std::optional<std::vector<Row>> ctx;
    Closure(const Program& p_, const Program& c_, const State& f_) : p(p_), c(c_), f(f_), ctx(pathContext(p_, f_)) {}
    Row symbolRow(unsigned k) const {
        const auto bytes = literalBytes(p, static_cast<int>(k));
        return bytes ? rowConst(p, static_cast<__int128>(*bytes)) : rowUnit(p, k);
    }
    bool entails(const std::optional<Row>& goal) const { return ctx && goal && pathEntails(*ctx, *goal); }
    // Lean `closureRow`: the consumer member's value row at the producer's return.
    std::optional<Row> row(unsigned m) const {
        const auto root = producerRoot(p);
        if (!root || !p.integerRecord || !c.integerRecord) return {};
        const auto i = ordinalAt(*c.integerRecord, *p.integerRecord, m);
        const auto live = f.allocations.find(*root);
        if (!i || live == f.allocations.end()) return {};
        if (const auto y = live->second.symbols.find(*i); y != live->second.symbols.end()) return symbolRow(y->second);
        if (const auto v = live->second.cells.find(*i); v != live->second.cells.end())
            return rowConst(p, static_cast<__int128>(v->second));
        return {};
    }
    // Lean `closureBounds` (`childBounds`): the current child's nonempty prefix bounds, and its own
    // captured key when its binding is sized.
    std::optional<std::vector<Row>> bounds() const {
        const auto cs = producerChild(p);
        if (!cs) return {};
        const auto child = f.allocations.find(*cs);
        if (child == f.allocations.end() || !child->second.prefixBounds || child->second.prefixBounds->empty()) return {};
        std::vector<Row> out;
        for (unsigned k : *child->second.prefixBounds) out.push_back(symbolRow(k));
        if (const auto k = bytesKey(f, *cs)) out.push_back(symbolRow(*k));
        return out;
    }
    bool scalar(unsigned m) const {
        const auto r = row(m);
        if (!r) return false;
        const __int128 max = (((__int128)1) << (c.sizeBits ? c.sizeBits : 64)) - 1;
        return entails(rowSub(rowConst(p, 0), *r)) && entails(rowSub(*r, rowConst(p, max)));
    }
    bool relation(const EntryRelation& r) const {
        const auto ra = row(r.a), rb = row(r.b);
        const auto goal = ra && rb ? rowSub(*ra, *rb) : std::nullopt;
        if (!r.ifPositive) return ra && rb && entails(goal);
        const auto rx = row(*r.ifPositive);
        if (!rx || !ra || !rb) return false;
        if (entails(*rx)) return true;
        const auto positive = rowSub(rowConst(p, 1), *rx);
        if (!positive) return false;
        State assumed = f;
        assumed.facts.insert(assumed.facts.begin(), *positive);
        const auto extended = pathContext(p, assumed);
        return extended && goal && pathEntails(*extended, *goal);
    }
    bool prefix(unsigned m) const {
        const auto rl = row(m);
        if (!rl) return false;
        if (entails(*rl)) return true;
        const auto bs = bounds();
        return bs && std::all_of(bs->begin(), bs->end(), [&](const Row& b) { return entails(rowSub(*rl, b)); });
    }
    // Lean `closureChild` / `childPositive`.
    bool child() const {
        const auto& e2 = *c.entryRecord;
        const auto cs = producerChild(p);
        if (!e2.child || !cs) return !e2.child && !cs;
        if (f.bindings[*cs] == knownNull) return e2.child->nullable;
        if (const auto k = bytesKey(f, *cs)) {
            const auto bytes = literalBytes(p, static_cast<int>(*k));
            const auto range = f.ranges.find(*k);
            const bool positive = (bytes && *bytes > 0) || (range != f.ranges.end() && range->second.first > 0);
            return positive || entails(rowSub(rowConst(p, 1), symbolRow(*k)));
        }
        if (ownerBinding(f, *cs)) {
            if (p.exitRecord) return false;
            const auto live = f.allocations.find(*cs);
            const auto entry = entryState(p);
            const auto initial = entry.allocations.find(*cs);
            return live != f.allocations.end() && initial != entry.allocations.end() &&
                live->second.incarnation == initial->second.incarnation;
        }
        return false;
    }
    // Lean `interfaceClosure`: a consumer premising an interface at entry receives exactly it.
    bool interface() const {
        if (!c.entryInterface) return true;
        const auto mine = p.exitRecord ? exportedInterface(p, f) : receiverInterface(p, f);
        const auto theirs = entryInterfaceOf(c);
        return theirs && mine == theirs;
    }
    bool all() const {
        const auto& e2 = *c.entryRecord;
        return interface() && std::all_of(e2.scalars.begin(), e2.scalars.end(), [&](const EntryScalar& x) { return scalar(x.member); }) &&
            std::all_of(e2.relations.begin(), e2.relations.end(), [&](const EntryRelation& r) { return relation(r); }) &&
            (!e2.initialized || prefix(*e2.initialized)) && child();
    }
    std::string line(const std::string& label, unsigned slots) const {
        const auto& e2 = *c.entryRecord;
        std::ostringstream o;
        o << "{\"return\":\"" << label << "\",\"state\":" << canonical(p, f, slots) << ",\"E5\":" << (child() ? "true" : "false")
          << ",\"E8\":[";
        for (size_t i = 0; i < e2.scalars.size(); ++i) o << (i ? "," : "") << (scalar(e2.scalars[i].member) ? "true" : "false");
        o << "],\"E9\":[";
        for (size_t i = 0; i < e2.relations.size(); ++i) o << (i ? "," : "") << (relation(e2.relations[i]) ? "true" : "false");
        o << "],\"E10\":" << (!e2.initialized ? "null" : prefix(*e2.initialized) ? "true" : "false");
        if (c.entryInterface) o << ",\"interface\":" << (interface() ? "true" : "false");
        o << '}';
        return o.str();
    }
};

// ---- Dispatch (L3b): the port of Lean `dispatchAdmitted`, `dispatchStores`, `dispatchHistory`, `summaryOf` ----
// The consumer side of a dispatch: the provider's declarations and premises, as a program without blocks.
Program dispatchStub(const DispatchSummary& S) {
    Program c;
    c.entryRecord = S.entry;
    c.integerRecord = S.layout;
    c.sizeBits = S.sizeBits;
    c.interfaceTable = S.table;
    c.entryInterface = S.iface;
    c.receiver = S.receiver;
    c.voidResult = S.voidResult;
    c.providerInputs = S.inputs;
    c.sourceRegions = S.regions;
    c.sourceDisjoint = S.disjoint;
    c.sourceUnshared = S.unshared;
    c.ownedFields = S.ownedFields;
    return c;
}
bool sameMembers(const IntegerRecordLayout& a, const IntegerRecordLayout& b) {
    if (a.bytes != b.bytes || a.members.size() != b.members.size()) return false;
    for (size_t i = 0; i < a.members.size(); ++i)
        if (a.members[i].type != b.members[i].type || a.members[i].bits != b.members[i].bits ||
            a.members[i].offset != b.members[i].offset || a.members[i].alignment != b.members[i].alignment) return false;
    return true;
}
// Lean `receiverReady`.
bool receiverReady(const Program& p, const State& f) {
    if (!p.entryRecord || !p.integerRecord) return false;
    const auto& e = *p.entryRecord;
    const auto entry = entryState(p);
    const auto& initial = entry.allocations.at(e.root);
    const auto root = f.allocations.find(e.root);
    if (f.bindings[e.root] != allocatorTag(e.instance) || f.extents[e.root] != static_cast<int>(e.key) ||
        !f.prefixes[e.root] || borrowed(f.bindings, e.root) || root == f.allocations.end() ||
        root->second.incarnation != initial.incarnation || root->second.allocator != e.instance ||
        root->second.token || root->second.extent != initial.extent || root->second.alignment != initial.alignment ||
        !hasObject(root->second)) return false;
    if (e.descriptor) {
        const auto cell = root->second.descriptors.find(e.descriptor->first);
        if (cell == root->second.descriptors.end() || cell->second != e.descriptor->second ||
            designated(f, e.descriptor->second) != std::optional<unsigned>(e.instance)) return false;
    }
    if (f.pending) return false;
    if (e.child) {
        const auto& c = *e.child;
        if (f.bindings[c.slot] == knownNull) return c.nullable;
        const auto child = f.allocations.find(c.slot);
        const auto& field = p.ownedFields.at(c.slot);
        if (f.bindings[c.slot] != allocatorTag(e.instance) || child == f.allocations.end() || borrowed(f.bindings, c.slot) ||
            child->second.installed != std::make_tuple(initial.incarnation, field.first, field.second) ||
            child->second.related != std::make_optional(std::make_pair(initial.incarnation, c.cap))) return false;
    }
    return true;
}
bool cmpInt(const std::string& op, std::int64_t a, std::int64_t b) {
    return op == "gt" ? a > b : op == "ge" ? a >= b : op == "lt" ? a < b : op == "le" ? a <= b : op == "eq" ? a == b : a != b;
}
std::optional<unsigned> scalarIndex(const DispatchSummary& S, unsigned m) {
    for (unsigned j = 0; j < S.entry.scalars.size(); ++j) if (S.entry.scalars[j].member == m) return j;
    return {};
}
bool unchanged(const OutcomeClass& cl, unsigned m) {
    return std::find(cl.unchanged.begin(), cl.unchanged.end(), m) != cl.unchanged.end();
}
std::optional<unsigned> postSymbol(const DispatchSummary& S, const OutcomeClass& cl, const DispatchCall& d, unsigned m) {
    const auto j = scalarIndex(S, m);
    if (!j) return {};
    const auto& from = unchanged(cl, m) ? d.current : d.fresh;
    if (*j >= from.size()) return {};
    return from[*j];
}

// L3b / M1 / M1.2 (Lean argumentOk): every argument meets its formal; shared by the live and the null-receiver
// application.
Result argumentsAdmitted(const Program& p, const State& f, const DispatchSummary& S, const DispatchCall& d) {
    if (d.args.size() != S.inputs.size()) return Result{"CR008", "dispatch not admitted (14)"};
    const auto ctx = pathContext(p, f);
    for (size_t i = 0; i < S.inputs.size(); ++i) {
        const auto [ord, kind] = S.inputs[i];
        const unsigned a = d.args[i];
        if (kind == "size") {
            if (a >= p.slots.size() || p.slots[a].kind != Kind::Extent || f.extents[a] == unknownExtent) return Result{"CR008", "dispatch not admitted (15)"};
        } else if (kind == "byte_source") {
            if (std::find(p.providerInputs.begin(), p.providerInputs.end(), std::make_pair(a, std::string("byte_source"))) ==
                p.providerInputs.end()) return Result{"CR008", "dispatch not admitted (16)"};
            if (S.disjoint.count(ord) && !p.sourceDisjoint.count(a)) return Result{"CR008", "dispatch not admitted (17)"};
            if (S.unshared.count(ord) && !p.sourceUnshared.count(a)) return Result{"CR008", "dispatch not admitted (18)"};
            if (const auto region = S.regions.find(ord); region != S.regions.end()) {
                if (region->second == 0 || region->second - 1 >= d.args.size()) return Result{"CR008", "dispatch not admitted (19)"};
                const unsigned la = d.args[region->second - 1];
                const auto lc = p.sourceRegions.find(a);
                if (la >= p.slots.size() || f.extents[la] == unknownExtent || lc == p.sourceRegions.end()) return Result{"CR008", "dispatch not admitted (20)"};
                const auto value = std::find_if(p.inputValues.begin(), p.inputValues.end(),
                                                [&](const std::array<unsigned,3>& v) { return v[0] == lc->second; });
                if (value == p.inputValues.end()) return Result{"CR008", "dispatch not admitted (21)"};
                const unsigned k = static_cast<unsigned>(f.extents[la]);
                const auto bytes = literalBytes(p, static_cast<int>(k));
                const Row rk = bytes ? rowConst(p, static_cast<__int128>(*bytes)) : rowUnit(p, k);
                const auto goal = rowSub(rk, rowUnit(p, (*value)[2]));
                if (!ctx || !goal || !pathEntails(*ctx, *goal)) return Result{"CR008", "dispatch not admitted (22)"};
            }
        } else return Result{"CR008", "dispatch not admitted (23)"};
    }
    return {};
}

Result dispatchStep(const Program& p, const State& f, const Block& b, std::vector<std::pair<unsigned, State>>& out) {
    const Result refused{"CR008", "dispatch not admitted: target, receiver, permission or provider premises not established"};
    const auto& d = *b.dispatch;
    const DispatchSummary* summary = nullptr;
#ifdef CRUST_FAULT_INJECTION
    // M1.2 qualification only (crust-ir-fault): one injected fault in the nullable direct application, named by
    // CRUST_FAULT_NULLABLE; each must be observable against the Lean reference.
    const char* faultEnv = std::getenv("CRUST_FAULT_NULLABLE");
    const std::string fault = d.nullable && faultEnv ? faultEnv : "";
#else
    const std::string fault;
#endif
    if (d.nullable) {
        // M1.2 (Lean nullableCallAdmitted): a nullable direct target, resolved directly; from a null receiver (the
        // caller's root slot null and no root lifetime live) its null-receiver outcomes with the caller's state
        // unchanged; otherwise the common application of its live summary below.
        const auto nt = p.nullableTargets.find(d.provider);
        if (nt == p.nullableTargets.end() || !p.entryRecord || !p.integerRecord || !p.factsSlot)
            return Result{"CR008", "dispatch not admitted (1)"};
        if (!p.directTargets.count(d.provider)) return Result{"CR008", "dispatch not admitted (2)"};
        const auto& N = nt->second;
        const auto& er = *p.entryRecord;
        if (er.root == d.recv && f.bindings[d.recv] == knownNull && !f.allocations.count(er.root) &&
            fault != "live-in-null") {
            const auto& L = N.live;
            if (L.consumes ? p.receiver.has_value()
                           : (L.receiver == ReceiverMode::Exclusive && p.receiver == ReceiverMode::Shared))
                return Result{"CR008", "dispatch not admitted (4)"};
            if (d.test && L.voidResult) return Result{"CR008", "dispatch not admitted (13)"};
            if (d.fresh.size() != L.entry.scalars.size()) return Result{"CR008", "dispatch not admitted (8)"};
            if (auto r = argumentsAdmitted(p, f, L, d); !r.code.empty()) return r;
            if (N.nullValues.empty()) return refused;
            if (fault == "drop-null-values") return {};
            for (const auto& v : N.nullValues) {
                const unsigned to = d.test && v && !cmpInt(d.test->first, *v, d.test->second)
                    ? b.successors[1] : b.successors[0];
                State st = f;
                if (fault == "fabricate-null") {  // a record identity manufactured at the null receiver
                    st.bindings[er.root] = allocatorTag(er.instance);
                    st.allocations[er.root] = AllocationRecord{er.instance, 0, std::nullopt, {}};
                }
                out.emplace_back(to, std::move(st));
            }
            return {};
        }
        summary = &N.live;
#ifdef CRUST_FAULT_INJECTION
        // keep-symbols: every class claims every scalar member unchanged but a replaced child's extent (the caller
        // keeps its facts about them)
        static thread_local DispatchSummary faulted;
        if (fault == "keep-symbols") {
            faulted = N.live;
            for (auto& cl : faulted.classes) {
                cl.unchanged.clear();
                for (const auto& sc : faulted.entry.scalars)
                    if (!faulted.entry.child || sc.member != faulted.entry.child->cap) cl.unchanged.push_back(sc.member);
            }
            summary = &faulted;
        }
#endif
    } else {
        const auto target = p.dispatchTargets.find(d.provider);
        if (target == p.dispatchTargets.end() || !p.entryRecord || !p.integerRecord || !p.factsSlot)
            return Result{"CR008", "dispatch not admitted (1)"};
        summary = &target->second;
    }
    const auto& S = *summary;
    const auto& e = *p.entryRecord;
    // target resolution: a direct call by directTargets (M1); a dispatch by the receiver's interface (checks 2, 6)
    const auto I = receiverInterface(p, f);
    if (d.direct ? !p.directTargets.count(d.provider) : !I) return Result{"CR008", "dispatch not admitted (2)"};
    // receiver identity and permission
    if (e.root != d.recv || !receiverReady(p, f)) return Result{"CR008", "dispatch not admitted (3)"};
    if (S.consumes ? p.receiver.has_value()
                   : (S.receiver == ReceiverMode::Exclusive && p.receiver == ReceiverMode::Shared)) return Result{"CR008", "dispatch not admitted (4)"};
    if (!sameMembers(*p.integerRecord, S.layout)) return Result{"CR008", "dispatch not admitted (5)"};
    // target identity: the receiver's own interface binds the slot to this provider, which premises that interface
    if (!d.direct) {
        const auto bound = std::find_if(I->second.begin(), I->second.end(), [&](const auto& x) { return x.first == d.slot; });
        if (bound == I->second.end() || bound->second != d.provider || S.table != I->first || S.iface != I->second)
            return Result{"CR008", "dispatch not admitted (6)"};
    }
    // the provider's entry premises at this point
    const Program stub = dispatchStub(S);
    if (!entryMatchesEntry(p, stub)) return Result{"CR008", "dispatch not admitted: declarations"};
    {
        const Closure k(p, stub, f);
        if (!k.interface()) return Result{"CR008", "dispatch not admitted: interface"};
        if (!k.child()) return Result{"CR008", "dispatch not admitted: E5"};
        for (const auto& sc : S.entry.scalars) if (!k.scalar(sc.member)) return Result{"CR008", "dispatch not admitted: E8"};
        for (const auto& r : S.entry.relations) if (!k.relation(r)) return Result{"CR008", "dispatch not admitted: E9"};
        if (S.entry.initialized && !k.prefix(*S.entry.initialized)) return Result{"CR008", "dispatch not admitted: E10"};
    }
    // E1 (Lean dispatchAdmitted): the caller's store and history agree on its owned child (null exactly when no
    // child lifetime is live)
    if (!S.consumes && e.child && (f.bindings[e.child->slot] == knownNull) == (f.allocations.count(e.child->slot) > 0))
        return Result{"CR008", "dispatch not admitted (24)"};
    // the claimed current symbols, and unused fresh symbols
    const auto root = f.allocations.find(e.root);
    if (d.current.size() != S.entry.scalars.size() || d.fresh.size() != S.entry.scalars.size()) return Result{"CR008", "dispatch not admitted (8)"};
    for (unsigned j = 0; j < S.entry.scalars.size(); ++j) {
        const auto y = root->second.symbols.find(S.entry.scalars[j].member);
        if (y == root->second.symbols.end() || y->second != d.current[j] || root->second.cells.count(S.entry.scalars[j].member))
            return Result{"CR008", "dispatch not admitted (9)"};
    }
    std::set<unsigned> freshSet(d.fresh.begin(), d.fresh.end());
    if (freshSet.size() != d.fresh.size()) return Result{"CR008", "dispatch not admitted (10)"};
    for (unsigned k : d.fresh) {
        // (Lean freshOk) a fresh symbol is never an extent literal, whose rows read it as its constant
        if (k >= p.slots.size() || p.slots[k].kind != Kind::Symbol || f.ranges.count(k) ||
            std::find(d.current.begin(), d.current.end(), k) != d.current.end() ||
            std::any_of(p.literals.begin(), p.literals.end(), [&](const auto& l) { return l.symbol == k; }))
            return Result{"CR008", "dispatch not admitted (11)"};
        for (const auto& r : f.facts) if (k + 1 < r.size() && r[k + 1] != 0) return Result{"CR008", "dispatch not admitted (12)"};
    }
    if (d.test && S.voidResult) return Result{"CR008", "dispatch not admitted (13)"};
    // arguments
    if (auto r = argumentsAdmitted(p, f, S, d); !r.code.empty()) return r;
    // outcomes
    const unsigned bits = p.sizeBits ? p.sizeBits : 64;
    const auto slotRow = [&](unsigned k) {
        const auto bytes = literalBytes(p, static_cast<int>(k));
        return bytes ? rowConst(p, static_cast<__int128>(*bytes)) : rowUnit(p, k);
    };
    std::optional<unsigned> capJ;
    if (S.entry.child) capJ = scalarIndex(S, S.entry.child->cap);
    const bool callerNull = e.child && f.bindings[e.child->slot] == knownNull;
    for (const auto& cl : S.classes) {
        // E1 (Lean withEntry): applicable from the caller's child state only (destruction: from any state)
        if (!S.consumes && cl.entryNull != callerNull && fault != "skip-e1") continue;
        State st = f;
        if (S.consumes) {
            // destruction: the record's and its child's lifetimes end, with every permission
            for (unsigned slot : {e.root, e.child ? e.child->slot : e.root}) {
                st.bindings[slot] = empty;
                st.extents[slot] = unknownExtent;
                st.prefixes[slot].reset();
                st.allocations.erase(slot);
            }
        } else {
            std::vector<Row> plain;
            std::vector<std::pair<Row,Row>> conds;
            for (const auto& r : S.entry.exitRelations) {
                const auto a = postSymbol(S, cl, d, r.a), bb = postSymbol(S, cl, d, r.b);
                if (!a || !bb) return refused;
                const auto ab = rowSub(slotRow(*a), slotRow(*bb));
                if (!ab) return refused;
                if (!r.ifPositive) plain.push_back(*ab);
                else {
                    const auto x = postSymbol(S, cl, d, *r.ifPositive);
                    if (!x) return refused;
                    conds.emplace_back(slotRow(*x), *ab);
                }
            }
            // changed scalars: fresh symbols ranging over size_t (a replacement's captured extent from 1)
            auto& rootRec = st.allocations.at(e.root);
            for (unsigned j = 0; j < S.entry.scalars.size(); ++j) {
                const unsigned m = S.entry.scalars[j].member;
                if (unchanged(cl, m)) continue;
                const std::uint64_t lo = cl.child == ChildOutcome::Replace && capJ == j ? 1 : 0;
                const std::uint64_t hi = bits >= 64 ? ~std::uint64_t(0) : (std::uint64_t(1) << bits) - 1;
                st.ranges[d.fresh[j]] = {lo, hi};
                rootRec.symbols[m] = d.fresh[j];
            }
            std::optional<std::vector<unsigned>> bound;
            if (S.entry.initialized) {
                const auto m = postSymbol(S, cl, d, *S.entry.initialized);
                if (m) bound = std::vector<unsigned>{*m};
            }
            if (cl.child == ChildOutcome::Replace && e.child) {
                const auto& c = *e.child;
                if (!capJ || unchanged(cl, c.cap)) return refused;
                const unsigned kc = d.fresh[*capJ];
                const auto& field = p.ownedFields.at(c.slot);
                const unsigned rootInc = rootRec.incarnation;
                retireViews(st.bindings, c.slot);
                st.allocations.erase(c.slot);
                AllocationRecord record{e.instance, 0, std::nullopt, {}};
                record.entryExtent = true;  // the captured extent is its extent member's fresh symbol
                record.captured = kc;
                record.installed = std::make_tuple(rootInc, field.first, field.second);
                record.related = std::make_pair(rootInc, c.cap);
                record.prefixBounds = bound;
                record.incarnation = st.nextIncarnation++;
                st.allocations[c.slot] = std::move(record);
                st.bindings[c.slot] = allocatorTag(e.instance);
                st.extents[c.slot] = static_cast<int>(kc);
                st.prefixes[c.slot] = 0;
            } else if (cl.child == ChildOutcome::Preserve && e.child) {
                const auto child = st.allocations.find(e.child->slot);
                if (child == st.allocations.end()) return refused;
                if (bound) child->second.prefixBounds = bound;  // the same lifetime keeps its evidence otherwise
            } else if (cl.child == ChildOutcome::Null && e.child) {
                // Lean keptHistory/classStore: a null child at the provider's return. From a live child the
                // verified provider ended it (nothing else is live at its return); from a null one it stays
                // null. Either way the caller's child lifetime ends and its binding is null.
                const unsigned cs = e.child->slot;
                retireViews(st.bindings, cs);
                st.allocations.erase(cs);
                st.bindings[cs] = knownNull;
                st.prefixes[cs].reset();
            }
            // one state per assignment of the conditional exit relations
            std::vector<std::vector<Row>> combos{{}};
            for (auto it = conds.rbegin(); it != conds.rend(); ++it) {
                std::vector<std::vector<Row>> next;
                const auto notX = rowSub(rowConst(p, 1), it->first);
                if (!notX) return refused;
                for (const auto& r : combos) {
                    auto a = r; a.insert(a.begin(), it->first);
                    auto c2 = r; c2.insert(c2.begin(), it->second); c2.insert(c2.begin(), *notX);
                    next.push_back(std::move(a));
                    next.push_back(std::move(c2));
                }
                combos = std::move(next);
            }
            for (const auto& combo : combos) {
                State one = st;
                one.facts.insert(one.facts.end(), plain.begin(), plain.end());
                one.facts.insert(one.facts.end(), combo.begin(), combo.end());
                const unsigned to = d.test && cl.value && !cmpInt(d.test->first, *cl.value, d.test->second)
                    ? b.successors[1] : b.successors[0];
                out.emplace_back(to, std::move(one));
            }
            continue;
        }
        const unsigned to = d.test && cl.value && !cmpInt(d.test->first, *cl.value, d.test->second)
            ? b.successors[1] : b.successors[0];
        out.emplace_back(to, std::move(st));
    }
    return {};
}
}  // namespace

// Lean `summaryOf`: a provider accepted by its own checker; classes of its actual returns by value and child
// outcome (never merged across either), each member unchanged when it holds its entry symbol at every return of
// the class; refused when a return is not admissible.
std::optional<DispatchSummary> summaryOf(const Program& P) {
    if (!P.entryRecord || !P.integerRecord) return {};
    std::vector<CapturedExit> exits;
    if (!analyze(P, nullptr, {}, nullptr, &exits).code.empty()) return {};
    DispatchSummary S;
    S.entry = *P.entryRecord;
    S.layout = *P.integerRecord;
    S.sizeBits = P.sizeBits;
    S.table = P.interfaceTable;
    S.iface = P.entryInterface;
    S.receiver = P.receiver;
    S.voidResult = P.voidResult;
    S.inputs = P.providerInputs;
    S.regions = P.sourceRegions;
    S.disjoint = P.sourceDisjoint;
    S.unshared = P.sourceUnshared;
    S.ownedFields = P.ownedFields;
    const auto& e = *P.entryRecord;
    if (!P.receiver) {
        if (!P.voidResult) return {};
        S.consumes = true;
        S.classes = {OutcomeClass{std::nullopt, ChildOutcome::Null, {}}};
        return S;
    }
    const auto entry = entryState(P);
    // E1 (Lean summaryOf): each entry state's returns, keyed with that state's child state (null or live).
    std::vector<std::pair<CapturedExit, bool>> tagged;
    for (const auto& seed : entryStates(P)) {
        std::vector<CapturedExit> own;
        const std::vector<State> single{seed};
        if (!analyze(P, nullptr, {}, &single, &own).code.empty()) return {};
        const bool null = e.child && seed.bindings[e.child->slot] == knownNull;
        for (auto& x : own) tagged.push_back({std::move(x), null});
    }
    using Key = std::tuple<std::optional<std::int64_t>, ChildOutcome, bool>;
    std::vector<std::pair<Key, std::vector<unsigned>>> keyed;
    for (const auto& [x, startNull] : tagged) {
        if (x.op != Op::End) continue;
        const Closure self(P, P, x.state);
        const auto root = x.state.allocations.find(e.root);
        if (root == x.state.allocations.end()) return {};
        for (const auto& sc : e.scalars) if (!self.scalar(sc.member)) return {};
        std::optional<ChildOutcome> child;
        if (e.child) {
            const auto& c = *e.child;
            if (x.state.bindings[c.slot] == knownNull) child = ChildOutcome::Null;
            else if (const auto k = bytesKey(x.state, c.slot)) {
                const auto held = root->second.symbols.find(c.cap);
                if (held != root->second.symbols.end() && held->second == *k && !root->second.cells.count(c.cap)) {
                    const auto bytes = literalBytes(P, static_cast<int>(*k));
                    const auto range = x.state.ranges.find(*k);
                    const bool positive = (bytes && *bytes > 0) || (range != x.state.ranges.end() && range->second.first > 0) ||
                        self.entails(rowSub(rowConst(P, 1), self.symbolRow(*k)));
                    if (!positive) return {};
                    child = ChildOutcome::Replace;
                }
            } else if (ownerBinding(x.state, c.slot)) {
                const auto live = x.state.allocations.find(c.slot);
                const auto initial = entry.allocations.find(c.slot);
                if (live != x.state.allocations.end() && initial != entry.allocations.end() &&
                    live->second.incarnation == initial->second.incarnation) child = ChildOutcome::Preserve;
            }
        }
        if (!child) return {};
        std::vector<unsigned> same;
        for (const auto& sc : e.scalars) {
            const auto y = root->second.symbols.find(sc.member);
            if (y != root->second.symbols.end() && y->second == sc.symbol && !root->second.cells.count(sc.member))
                same.push_back(sc.member);
        }
        keyed.push_back({{x.value, *child, startNull}, same});
    }
    std::vector<Key> keys;
    for (const auto& k : keyed) if (std::find(keys.begin(), keys.end(), k.first) == keys.end()) keys.push_back(k.first);
    if (keys.empty()) return {};
    for (const auto& k : keys) {
        std::optional<std::vector<unsigned>> common;
        for (const auto& x : keyed) {
            if (x.first != k) continue;
            if (!common) { common = x.second; continue; }
            std::vector<unsigned> next;
            for (unsigned m : *common) if (std::find(x.second.begin(), x.second.end(), m) != x.second.end()) next.push_back(m);
            common = std::move(next);
        }
        S.classes.push_back(OutcomeClass{std::get<0>(k), std::get<1>(k), *common, std::get<2>(k)});
    }
    return S;
}

// M1.2 (Lean nullableSummaryOf): a borrowed provider whose root is nullable, accepted from its live starts (its live
// summary, exactly summaryOf) and from its null start (every return leaves nothing live), with the values of its
// null-start normal returns (non-empty).
std::optional<NullableSummary> nullableSummaryOf(const Program& P) {
    if (!P.entryRootNullable || !P.receiver || !P.entryRecord) return {};
    const auto live = summaryOf(P);
    if (!live) return {};
    const std::vector<State> null{nullRootState(P)};
    std::vector<CapturedExit> exits;
    if (!analyze(P, nullptr, {}, &null, &exits, true).code.empty()) return {};
    NullableSummary N;
    N.live = *live;
    for (const auto& x : exits) {
        if (x.op != Op::End) continue;
        const std::optional<std::int64_t> v = P.voidResult ? std::nullopt : x.value;
        if (std::find(N.nullValues.begin(), N.nullValues.end(), v) == N.nullValues.end()) N.nullValues.push_back(v);
    }
    if (N.nullValues.empty()) return {};
    return N;
}

namespace {
}  // namespace

Result closure(const Program& p, const Program& c, std::string& report) {
    std::ostringstream out;
    const bool factory = p.pointerResult && exitMatchesEntry(p, c);
    const bool borrowedProducer = !p.pointerResult && p.receiver && entryMatchesEntry(p, c);
    if (!c.entryRecord || !(factory || borrowedProducer)) {
        report = "{\"verdict\":\"unsupported\"}\n";
        return {"CR900", "closure outside the admitted producer, consumer or declaration profile"};
    }
    std::vector<CapturedExit> exits;
    const auto produced = analyze(p, nullptr, {}, nullptr, &exits);
    const unsigned slots = static_cast<unsigned>(p.slots.size());
    std::vector<std::string> lines;
    std::set<std::string> distinct;
    bool closed = true;
    for (const auto& x : exits) {
        std::string line;
        if (factory) {
            if (x.op == Op::ExportNull) line = "{\"return\":\"null\",\"state\":" + canonical(p, x.state, slots) + "}";
            else if (x.op == Op::ExportRecord) {
                const Closure k(p, c, x.state);
                closed = closed && k.all();
                line = k.line("exported", slots);
            } else continue;
        } else {
            if (x.op != Op::End) continue;
            const Closure k(p, c, x.state);
            closed = closed && k.all();
            line = k.line(p.voidResult ? "void" : x.value ? std::to_string(*x.value) : "unknown", slots);
        }
        if (distinct.insert(line).second) lines.push_back(line);
    }
    for (const auto& l : lines) out << l << '\n';
    const bool producerOk = produced.code.empty();
    out << "{\"producer\":\"" << (producerOk ? "accepted" : "rejected") << "\"}\n";
    const bool accepted = producerOk && closed && !exits.empty();
    out << "{\"verdict\":\"" << (accepted ? "accepted" : "rejected") << "\"}\n";
    report = out.str();
    if (!producerOk) return produced.code.rfind("CR9", 0) == 0 ? produced : Result{produced.code, "producer: " + produced.message, produced.line};
    if (!accepted) return {"CR008", "a producer return does not meet the consumer's entry premises"};
    return {};
}

std::string dump(const Program& p) {
    if (!checkInstructionForms(p).code.empty()) return {};
    std::ostringstream out;
    out << "crust-ir 1\n";
    auto projection = [&](const IntProjection& f) {
        out << f.record << ' ' << f.member << ' ' << f.type << ' ' << f.bits << ' ' << f.bitOffset;
    };
    if (p.scalarSignatureBits) out << "scalar_function " << (p.voidResult ? "void " : p.pointerResult ? "pointer " : "int ") << p.scalarSignatureBits << '\n';
    for (const auto& entry : p.localEntries) {
        if (entry.first) out << "local_entry " << entry.first;
        else out << "formal_entry 0";
        const auto& parameters = entry.second.parameters;
        if (entry.second.returnsVoid) out << " void";
        bool legacy = !entry.second.returnsVoid && !parameters.empty() && parameters.front().use == FormalUse::Int &&
            std::all_of(std::next(parameters.begin()),parameters.end(),[](auto f){return f.use == FormalUse::Place;});
        if (!legacy) out << " params";
        for (auto f : parameters) {
            if (f.use == FormalUse::Int) { if (!legacy) out << " int"; continue; }
            if (!legacy) {
                switch (f.use) {
                case FormalUse::Shared: out << " shared"; break;
                case FormalUse::NullableShared: out << " nullable_shared"; break;
                case FormalUse::Exclusive: out << " exclusive"; break;
                default: out << " place";
                }
            }
            out << ' ' << f.slot;
        }
        out << '\n';
    }
    for (const auto& [pc,signature] : p.localEntries) {
        if (const auto& c = signature.consumedChild)
            out << "consume_child " << pc << ' ' << c->receiverOrdinal << ' ' << c->record << ' '
                << c->member << ' ' << c->operandSlot << ' ' << c->allocatorSlot << '\n';
    }
    if (p.integerRecord) {
        const auto& r = *p.integerRecord;
        if (r.typed) {
            out << "typed_record " << r.record << ' ' << r.bytes << ' ' << r.alignment << ' ' << r.pointerBits;
            for (const auto& m : r.members) out << ' ' << m.type << ':' << m.bits << ':' << m.offset << ':' << m.alignment;
        } else {
            out << "integer_record " << r.record << ' ' << r.bytes << ' ' << r.alignment << ' ' << r.intAlignment;
            for (unsigned offset : r.offsets) out << ' ' << offset;
        }
        out << '\n';
        if (p.interfaceTable) out << "interface_table " << p.interfaceTable->first << ' ' << p.interfaceTable->second << '\n';

    }
    if (p.sharedInput) {
        const auto& input = *p.sharedInput;
        out << "nullable_shared " << input.parameter << ' ' << input.slot << ' ';
        projection(input.resultField);
        out << ' ' << input.onNull << '\n';
    }
    if (!p.interfaceLayout.empty())
        out << "interface_result " << p.interfaceLayout << ' ' << p.interfaceMember << ' ' << p.interfaceType << '\n';
    if (p.aggregate) {
        const auto& tree = *p.aggregate;
        out << (!tree.mode ? "aggregate_storage " : tree.mode == PackageMode::Mutate ? "aggregate_mut " :
                p.borrowShape ? "aggregate_borrow " : tree.mode == PackageMode::Consume ? "aggregate_drop " : "aggregate_result ") << tree.root << ' '
            << (tree.allocator ? std::to_string(*tree.allocator) : "default");
        for (auto field : tree.fields) out << ' ' << field;
        out << '\n';
        for (const auto& [child, field] : p.ownedFields)
            out << "owned_field " << child << ' ' << field.first << ' ' << field.second << '\n';
        if (const auto& e = p.entryRecord) {
            out << "entry_record " << e->root << ' ' << e->instance << ' ' << e->key << ' ' << e->alignment << '\n';
            if (e->descriptor) out << "entry_descriptor " << e->descriptor->first << ' ' << e->descriptor->second << '\n';
            if (e->child) out << "entry_child " << e->child->slot << ' ' << e->child->cap << ' '
                              << (e->child->nullable ? "nullable" : "live") << '\n';
            if (p.receiver) out << "receiver " << (*p.receiver == ReceiverMode::Shared ? "shared" : "exclusive") << '\n';
            if (p.entryRootNullable) out << "entry_root_nullable\n";
            for (const auto& s : e->scalars) out << "entry_scalar " << s.member << ' ' << s.symbol << '\n';
            for (const auto& r : e->relations) {
                if (r.ifPositive) out << "entry_relation le_if_positive " << *r.ifPositive << ' ' << r.a << ' ' << r.b << '\n';
                else out << "entry_relation le " << r.a << ' ' << r.b << '\n';
            }
            for (const auto& r : e->exitRelations) {
                if (r.ifPositive) out << "exit_relation le_if_positive " << *r.ifPositive << ' ' << r.a << ' ' << r.b << '\n';
                else out << "exit_relation le " << r.a << ' ' << r.b << '\n';
            }
            if (e->initialized) out << "entry_initialized " << *e->initialized << '\n';
            if (e->prefixPreserved) out << "resize_preserves_prefix\n";
            for (const auto& [ordinal, kind] : p.providerInputs) out << "provider_input " << ordinal << ' ' << kind << '\n';
            // M5: source premises name declared provider formals, so they follow the provider inputs.
            for (const auto& [src, len] : p.sourceRegions) out << "source_region " << src << ' ' << len << '\n';
            for (unsigned src : p.sourceDisjoint) out << "source_disjoint " << src << '\n';
            for (unsigned src : p.sourceUnshared) out << "source_unshared " << src << '\n';
            if (p.entryInterface) {
                out << "entry_interface";
                for (const auto& [o, d] : *p.entryInterface) out << ' ' << o << ':' << d;
                out << '\n';
            }
            if (p.factsSlot) out << "path_facts " << *p.factsSlot << '\n';
            for (const auto& [ordinal, local, symbol] : p.inputValues)
                out << "input_value " << ordinal << ' ' << local << ' ' << symbol << '\n';
        }
        if (const auto& e = p.exitRecord) {
            out << "exit_record " << e->root << ' ' << e->instance << ' ' << e->key << ' ' << e->alignment << '\n';
            if (e->descriptor) out << "exit_descriptor " << e->descriptor->first << ' ' << e->descriptor->second << '\n';
            if (e->child) out << "exit_child " << e->child->first << ' ' << e->child->second << '\n';
        }
        for (const auto& r : tree.extents)
            out << "extent_relation " << r.field << ' ' << r.metadata << ' ' << r.symbol << '\n';
    }
    for (const auto& [child, extent] : p.ownedExtents)
        out << "owned_extent " << child << ' ' << extent.first << ' ' << extent.second << '\n';
    for (const auto& [token, bits] : p.tokens)
        out << "token " << token << ' ' << bits << '\n';
    for (const auto& [id, name] : p.designators)
        out << "designator " << id << ' ' << name << '\n';
    for (const auto& claim : p.prefixes)
        out << "prefix_result " << claim.owner << ' ' << claim.symbol << ' ' << claim.bytes << '\n';
    for (const auto& claim : p.metadataResults)
        out << "metadata_result " << claim.slot << ' ' << claim.symbol << '\n';
    for (const auto& binding : p.indices)
        out << "view_index " << binding.view << ' ' << binding.metadata << '\n';
    for (const auto& request : p.resizeSizes)
        out << "resize_size " << request.block << ' ' << request.metadata << '\n';
    for (const auto& claim : p.initializedThrough)
        out << "initialized_through " << claim.owner << ' ' << claim.metadata << '\n';
    writeProjection(out, p);
    for (auto [allocator,alignment] : p.allocatorAlignments)
        out << "allocator_alignment " << allocator << ' ' << alignment << '\n';
    for (auto descriptor : p.allocatorInstances)
        out << "allocator_instance " << descriptor << '\n';
    if (p.sizeBits) out << "size_bits " << p.sizeBits << '\n';
    for (const auto& literal : p.literals)
        out << "extent_literal " << literal.symbol << ' ' << literal.bytes << '\n';
    for (const auto& range : p.ranges)
        out << "view_range " << range.view << ' ' << range.offset << ' ' << range.length
            << (range.exclusive ? " exclusive" : " shared") << '\n';
    if (p.scalars) writeScalarDeclarations(out,*p.scalars);
    for (unsigned n = 0; n < p.slots.size(); ++n)
        out << "slot " << n << ' ' << kindName(p.slots[n].kind) << '\n';
    // L3b: embedded provider graphs, each as read.
    for (const auto& [id, text] : p.providerGraphs)
        out << "provider " << id << (p.directTargets.count(id) ? " direct" : "") << '\n' << text << "end_provider\n";
    for (unsigned n = 0; n < p.blocks.size(); ++n) {
        out << "block " << n << '\n';
        for (unsigned index = 0; index < p.blocks[n].instructions.size(); ++index) {
            const auto& i = p.blocks[n].instructions[index];
            if (i.op == Op::ArgumentInt || i.op == Op::CallLocal) {
                out << "  " << name(i.op);
                if (i.op == Op::CallLocal) {
                    bool legacy = !i.arguments.empty() && i.arguments.front().index() == 0 &&
                        std::count_if(i.arguments.begin(),i.arguments.end(),[](auto a){return a.index() == 0;}) == 1;
                    out << ' ' << i.a;
                    if (!legacy) out << " args";
                    for (auto arg : i.arguments) {
                        if (auto site = std::get_if<DefinitionSite>(&arg))
                            out << (legacy ? " " : " int ") << site->block << ' ' << site->instruction;
                        else out << (legacy ? " " : " place ") << std::get<unsigned>(arg);
                    }
                } else if (i.a) out << ' ' << i.a;
                out << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::NotEqualInt) {
                out << "  not_equal_int";
                for (auto site : *i.operands) out << ' ' << site.block << ' ' << site.instruction;
                out << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::DefineInt) {
                out << "  define_int " << *i.literal << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::ReleaseSized) {
                out << "  release_sized " << i.a << ' ' << i.b << ' ';
                if (i.projection)
                    out << "member " << i.projection->record << ' ' << i.projection->member << ' ' << i.projection->type << ' '
                        << i.projection->bits << ' ' << i.projection->bitOffset;
                else
                    out << i.value->block << ' ' << i.value->instruction;
                out << ' ' << i.offset->block << ' ' << i.offset->instruction << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::AllocatorCopy || i.op == Op::AllocatorRequire || i.op == Op::AllocatorInvalidate) {
                out << "  " << name(i.op) << ' ' << i.a;
                if (i.op != Op::AllocatorInvalidate) out << ' ' << i.b;
                out << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::DestroySizedValue) {
                out << "  destroy_sized_value " << i.a << ' ' << i.b << ' ' << i.value->block
                    << ' ' << i.value->instruction << " @" << i.line << '\n';
                continue;
            }
            if (i.rootScalar) {
                const auto& r = *i.rootScalar;
                out << "  " << name(i.op) << ' ' << i.a << ' ' << r.field.receiver << ' '
                    << r.field.record << ' ' << r.field.member << " int " << r.bits << ' ' << r.alignment;
                if (i.value) out << ' ' << i.value->block << ' ' << i.value->instruction;
                out << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::StoreDescriptor || i.op == Op::LoadDescriptor) {
                const auto& f = *i.projection;
                out << "  " << name(i.op) << ' ' << i.a << ' ' << f.record << ' ' << f.member << ' ' << f.bitOffset
                    << ' ' << i.b << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::ValueInput || i.op == Op::ValueSet) {
                out << "  " << name(i.op) << ' ' << i.a << ' ' << i.b << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::StoreValue || i.op == Op::StoreFunction) {
                const auto& f = *i.projection;
                out << "  " << name(i.op) << ' ' << i.a << ' ' << f.record << ' ' << f.member << ' ' << f.bitOffset << ' '
                    << (i.op == Op::StoreValue ? static_cast<std::uint64_t>(i.b) : static_cast<std::uint64_t>(*i.literal))
                    << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::ValueArith || i.op == Op::ValueScale) {
                const auto operand = [](const std::pair<bool,std::uint64_t>& o) {
                    return std::string(o.first ? "v:" : "c:") + std::to_string(o.second); };
                out << "  " << (i.op == Op::ValueScale ? (i.mul ? "value_mul " : "value_div ") :
                                i.add ? "value_add " : "value_sub ") << i.a << ' ' << operand(i.arith->first) << ' '
                    << operand(i.arith->second) << ' ' << i.b << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::CopyBytes) {  // M5: copy_bytes CHILD OFF N END SRC
                out << "  copy_bytes " << i.a << ' ' << i.arith->first.second << ' ' << i.arith->second.second << ' '
                    << i.b << ' ' << *i.literal << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::LoadValue) {
                const auto& f = *i.projection;
                out << "  load_value " << i.a << ' ' << f.record << ' ' << f.member << ' ' << f.bitOffset << ' ' << i.b
                    << ' ' << *i.literal << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::StorePointer || i.op == Op::TestPointer) {
                const auto& f = *i.projection;
                out << "  " << name(i.op) << ' ' << i.a << ' ' << f.record << ' ' << f.member << ' ' << f.bitOffset;
                if (i.op == Op::StorePointer) out << (*i.literal ? " nonnull" : " null");
                out << " @" << i.line << '\n';
                continue;
            }
            if (i.op == Op::ReadField || i.op == Op::LoadMember || i.op == Op::StoreMember) {
                out << "  " << name(i.op) << ' ' << i.a << ' ';
                projection(*i.projection);
                if (i.value) out << ' ' << i.value->block << ' ' << i.value->instruction;
                out << " @" << i.line << '\n';
                continue;
            }
            out << "  " << name(i.op);
            if (i.op != Op::ExportNull) out << ' ' << i.a;
            if (i.op == Op::ScalarSlice || i.op == Op::ScalarSliceRead) {
                out << ' ' << i.b << ' ' << i.endTerm << ' ' << i.lengthTerm;
                if (i.op == Op::ScalarSliceRead) out << ' ' << i.indexTerm;
            }
            else if (i.op == Op::ScalarByteWrite || i.op == Op::ScalarByteRead)
                out << ' ' << i.b << ' ' << i.endTerm;
            else if (binary(i.op)) out << ' ' << i.b;
            out << " @" << i.line << '\n';
        }
        const auto& result = p.blocks[n].scalarReturn;
        if (auto definition = std::get_if<DefinitionSite>(&result)) {
            out << "  return_value " << definition->block << ' ' << definition->instruction << '\n';
            continue;
        }
        if (auto literal = std::get_if<std::int64_t>(&result)) {
            out << "  return_int " << *literal << '\n';
            continue;
        }
        if (p.blocks[n].unreachable) { out << "  unreachable\n"; continue; }
        if (auto condition = p.blocks[n].valueCondition) {
            out << "  branch_value " << condition->block << ' ' << condition->instruction;
            for (auto target : p.blocks[n].successors) out << ' ' << target;
            out << '\n';
            continue;
        }
        if (p.blocks[n].scalarBranch) {
            const auto& b = *p.blocks[n].scalarBranch;
            out << "  scalar_branch " << b.comparison << ' ' << b.left << ' ' << b.right
                << ' ' << b.yes << ' ' << b.no << ' ' << b.mask << '\n';
            continue;
        }
        const auto& successors = p.blocks[n].successors;
        if (p.blocks[n].guard == Guard::None) out << (successors.empty() ? "  return" : "  edges");
        else {
            const auto& block = p.blocks[n];
            auto operand = [](const CompareOperand& o) { return (o.slot ? "v:" : "c:") + std::to_string(o.value); };
            if (block.guard == Guard::Query)
                out << "  query " << block.slot;
            else if (block.guard == Guard::Compare)
                out << "  compare_branch " << block.compare->op << ' ' << operand(block.compare->left) << ' '
                    << operand(block.compare->right);
            else if (block.guard == Guard::Resize)
                out << "  try_resize " << block.slot << ' ' << block.destination << ' ' << block.allocator << ' '
                    << block.extent << (block.resizeFailure == ResizeFailure::Consume ? " consume" : " preserve");
            else if (block.guard == Guard::ResizeChild)
                out << "  resize_child " << block.slot << ' ' << block.destination << ' ' << block.allocator << ' '
                    << block.extent << ' ' << block.request;
 else if (block.guard == Guard::Dispatch) {
                const auto& d = *block.dispatch;
                auto list = [](const std::vector<unsigned>& v) {
                    if (v.empty()) return std::string("-");
                    std::string text;
                    for (size_t k = 0; k < v.size(); ++k) text += (k ? "," : "") + std::to_string(v[k]);
                    return text;
                };
                std::string args;
                for (size_t k = 0; k < d.args.size(); ++k)
                    args += (k ? "," : "") + std::string(1, k < d.argKinds.size() ? d.argKinds[k] : 'v') + ":" +
                            std::to_string(d.args[k]);
                if (d.nullable) out << "  call_nullable " << d.recv << ' ';
                else if (d.direct) out << "  call " << d.recv << ' ';
                else out << "  dispatch " << d.slot << ' ' << d.recv << ' ';
                out << d.provider << ' ' << (args.empty() ? "-" : args) << ' '
                    << list(d.current) << ' ' << list(d.fresh) << ' '
                    << (d.test ? d.test->first + ":" + std::to_string(d.test->second) : std::string("none"));
            }
            else if (block.guard == Guard::Replace)
                out << "  try_replace " << block.slot << ' ' << block.destination << ' ' << block.allocator << ' ' << block.extent;
            else if (block.guard == Guard::TryAllocSized)
                out << "  try_alloc_sized " << block.slot << ' ' << block.allocator << ' ' << block.extent;
            else if (block.guard == Guard::TryAllocWith)
                out << "  try_alloc_with " << block.slot << ' ' << block.allocator;
            else
                out << (block.guard == Guard::TryAlloc ? "  try_alloc " : "  present ") << block.slot;
            if (block.allocationField) {
                const auto& f = *block.allocationField;
                out << " field " << f.receiver << ' ' << f.record << ' ' << f.member;
            }
            if (block.byteTerm) out << ' ' << *block.byteTerm;
            if (block.guard == Guard::TryAllocWith && block.byteTerm)
                out << (block.positiveRequest ? " positive" : " zero_allowed");
            out << " @" << block.line;
        }
        for (unsigned target : successors) out << ' ' << target;
        out << '\n';
    }
    return out.str();
}
}
