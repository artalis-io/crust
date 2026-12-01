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
struct State {
    Bindings bindings;
    // On owners this is allocation extent, on metadata places it is the stored value.
    // Symbols name immutable extent expressions within the admitted invocation.
    std::vector<int> extents;
    // A present prefix belongs to the allocation lifetime, even when it is zero.
    std::vector<std::optional<std::uint64_t>> prefixes;
    bool operator<(const State& other) const {
        return std::tie(bindings, extents, prefixes) < std::tie(other.bindings, other.extents, other.prefixes);
    }
};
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
    return op == Op::ScalarLoad || op == Op::ScalarStore || op == Op::ViewBind || op == Op::ExtentSet || op == Op::Move || op == Op::Shared || op == Op::Exclusive || op == Op::RegionAlloc || op == Op::DestroyWith || op == Op::ExportWith;
}
const char* name(Op op) {
    switch (op) {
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
    case Op::Shared: return "shared";
    case Op::Exclusive: return "exclusive";
    case Op::End: return "end";
    case Op::Read: return "read";
    case Op::Write: return "write";
    case Op::RegionAlloc: return "region_alloc";
    case Op::Reset: return "reset";
    case Op::DestroyWith: return "destroy_with";
    case Op::Export: return "export";
    case Op::ExportWith: return "export_with";
    case Op::ExportNull: return "export_null";
    case Op::ExportAggregate: return "export_aggregate";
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
    case Kind::Extent: return "extent";
    case Kind::Symbol: return "symbol";
    }
    return "invalid";
}
bool accepts(Op op, Kind a, Kind b) {
    switch (op) {
    case Op::Alloc: case Op::Destroy: return a == Kind::Owner || a == Kind::Region;
    case Op::Move: return (a == Kind::Owner || a == Kind::Region) && a == b;
    case Op::Shared: case Op::Exclusive: return (a == Kind::Owner || a == Kind::Child || a == Kind::Loan) && b == Kind::Loan;
    case Op::ViewBind: return a == Kind::Owner && b == Kind::View;
    case Op::InitBytes: case Op::ViewPark: case Op::ViewResume: return a == Kind::View;
    case Op::End: return a == Kind::Loan || a == Kind::View;
    case Op::Read: case Op::Write: return a == Kind::Owner || a == Kind::Child || a == Kind::Loan || a == Kind::View;
    case Op::RegionAlloc: return a == Kind::Region && b == Kind::Child;
    case Op::Reset: return a == Kind::Region;
    case Op::DestroyWith: case Op::ExportWith: return a == Kind::Owner && b == Kind::Allocator;
    case Op::Export: case Op::ExportAggregate: return a == Kind::Owner;
    case Op::ExtentSet: return (a == Kind::Extent || a == Kind::Symbol) && b == Kind::Extent;
    case Op::ScalarEval: case Op::ScalarStore: case Op::ScalarLoad: case Op::ExportNull: return false; // no slot operands
    }
    return false;
}
bool exports(Op op) {
    return op == Op::ExportAggregate || op == Op::Export || op == Op::ExportWith || op == Op::ExportNull;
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
    const bool opened = p.aggregate && p.aggregate->mode != PackageMode::Construct;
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
        if (s.kind < Kind::Owner || s.kind > Kind::View)
            return {"CR900", "unknown slot kind"};
    for (const auto& block : p.blocks) {
        if (block.guard != Guard::None &&
            ((block.guard != Guard::TryAlloc && block.guard != Guard::Present && block.guard != Guard::TryAllocWith && block.guard != Guard::TryAllocSized && block.guard != Guard::Replace) ||
             block.successors.size() != 2 || block.slot >= p.slots.size() ||
             p.slots[block.slot].kind != Kind::Owner))
            return {"CR900", "invalid guarded terminator", block.line};
        if ((block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized) &&
            (block.allocator >= p.slots.size() || p.slots[block.allocator].kind != Kind::Allocator))
            return {"CR900", "expected allocator parameter", block.line};
        if (block.guard == Guard::TryAllocSized && !positiveLiteral(block.extent))
            return {"CR900", "sized creation requires a positive target-width extent literal", block.line};
        if (opened && block.slot == p.aggregate->root &&
            (block.guard == Guard::TryAlloc || block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized))
            return {"CR900", "cannot rebind an opened root", block.line};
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
            if (i.op == Op::ScalarStore || i.op == Op::ScalarLoad) {
                if (!p.scalars || !p.aggregate || opened || i.a >= maxSlots || i.b >= p.scalars->terms.size())
                    return {"CR900", "invalid scalar field term", i.line};
                const auto& g = *p.scalars;
                const auto field = g.resultValues.find(i.a);
                const bool count = std::any_of(g.resultCounts.begin(),g.resultCounts.end(),
                    [&](const auto& pair) { return pair.second.first == i.a; });
                const auto& ty = g.terms[i.b].type;
                if ((!count && field == g.resultValues.end()) || (count && ty != g.sizeType) ||
                    (field != g.resultValues.end() && ty != field->second.first))
                    return {"CR900", "scalar access differs from result field type", i.line};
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
                    ? scalar(i.a) && std::any_of(p.aggregate->extents.begin(), p.aggregate->extents.end(),
                        [&](const ExtentRelation& r) { return r.metadata == i.b; })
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
    if (p.aggregate && p.aggregate->mode != PackageMode::Construct) {
        const auto& g = *p.aggregate;
        const int family = g.allocator ? allocatorTag(*g.allocator) : owning;
        initial.bindings[g.root] = family;
        for (auto field : g.fields) initial.bindings[field] = family;
        for (const auto& r : g.extents) initial.extents[r.field] = initial.extents[r.metadata] = static_cast<int>(r.symbol);
    }
    return initial;
}
Result step(const Program& p, const Instruction& i, State& current) {
    if (i.op == Op::ScalarEval || i.op == Op::ScalarStore || i.op == Op::ScalarLoad) return {}; // Numerical replay discharges this effect.
    auto& state = current.bindings;
    if (i.op == Op::ViewBind) {
        if (state[i.b] != empty) return {"CR002", "occupied view destination", i.line};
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
    auto error = [&](const char* code, const char* why) {
        return Result{code, p.slots[i.a].name + " " + why, i.line};
    };
    if (p.aggregate) {
        const auto& tree = *p.aggregate;
        auto access = fieldAccess(tree, state, i.a, i.line);
        if (!access.code.empty()) return access;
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
            for (const auto& r : tree.extents)
                if (current.extents[r.field] == unknownExtent || current.extents[r.field] != current.extents[r.metadata])
                    return error("CR008", "allocation extent and metadata disagree at invariant close");
            for (const auto& claim : p.prefixes) {
                const auto prefix = current.prefixes[claim.owner];
                if (!prefix || *prefix < claim.bytes || current.extents[claim.owner] != static_cast<int>(claim.symbol))
                    return error("CR008", "result extent or initialized-prefix obligation failed");
            }
            for (auto field : tree.fields) {
                current.prefixes[field].reset();
                retireViews(state, field);
                state[field] = empty;
                current.extents[field] = unknownExtent;
            }
            retireViews(state, tree.root);
            state[tree.root] = empty;
            current.extents[tree.root] = unknownExtent;
            current.prefixes[tree.root].reset();
            return {};
        }
        if (i.a == tree.root && (i.op == Op::Move || i.op == Op::Destroy || i.op == Op::DestroyWith ||
                                 i.op == Op::Shared || i.op == Op::Exclusive)) {
            for (auto field : tree.fields)
                if (!vacant(state[field])) return error("CR003", "has an outstanding owned field");
            if (i.op != Op::Shared && i.op != Op::Exclusive)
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
static Result analyze(const Program& p, std::string* witness) {
    Result schema = validate(p);
    if (!schema.code.empty()) return schema;
    using Item = std::pair<unsigned, State>;
    Item entry{0, entryState(p)};
    struct Witness { unsigned block; size_t parent; };
    constexpr size_t root = 0;
    std::vector<Witness> witnesses{{0, root}};
    std::map<Item, size_t> seen{{entry, root}};
    std::deque<Item> queue{entry};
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
        auto [index, current] = std::move(queue.front());
        auto& state = current.bindings;
        queue.pop_front();
        const auto witness = seen.at({index,current});
        const auto& block = p.blocks[index];
        for (const auto& i : block.instructions) {
            auto result = step(p, i, current);
            if (!result.code.empty()) return explain(std::move(result),witness);
        }
        if (block.unreachable) return {"CR902", "reached an unverified scalar continuation", block.line};
        if (block.successors.empty()) {
            if ((!p.interfaceLayout.empty() || (p.aggregate && p.aggregate->mode != PackageMode::Consume)) &&
                (block.instructions.empty() || !exports(block.instructions.back().op)))
                return explain({"CR007", "missing owning interface return"}, witness);
            for (unsigned n = 0; n < state.size(); ++n)
                if (!vacant(state[n])) return explain({"CR004", p.slots[n].name + " remains live at return"},witness);
        }
        const bool creates = block.guard == Guard::TryAlloc || block.guard == Guard::TryAllocWith || block.guard == Guard::TryAllocSized;
        if (p.aggregate && block.guard != Guard::None) {
            auto access = fieldAccess(*p.aggregate, state, block.slot, block.line);
            if (!access.code.empty()) return explain(std::move(access), witness);
        }
        if (creates && !vacant(state[block.slot]))
            return explain({"CR002", p.slots[block.slot].name + " already owns a resource", block.line}, witness);
        if (block.guard == Guard::Present && state[block.slot] == empty)
            return explain({"CR001", p.slots[block.slot].name + " has no initialized pointer to test", block.line}, witness);
        if (block.guard == Guard::Replace) {
            if (current.prefixes[block.slot])
                return explain({"CR008", "replacement of a tracked initialized prefix requires a preservation contract", block.line}, witness);
            if (state[block.slot] != allocatorTag(block.allocator))
                return explain({"CR006", "replacement requires matching live allocation", block.line}, witness);
            if (borrowed(state, block.slot) || !vacant(state[block.destination]))
                return explain({"CR003", "replacement conflicts with a loan or occupied result", block.line}, witness);
            const auto bytes = literalBytes(p, extentValue(p, current, block.extent));
            if (bytes && !*bytes)
                return explain({"CR008", "positive replacement cannot request zero bytes", block.line}, witness);
            if (current.extents[block.slot] == unknownExtent || extentValue(p, current, block.extent) == unknownExtent)
                return explain({"CR008", "unestablished replacement extent", block.line}, witness);
        }
        for (size_t edge = 0; edge < block.successors.size(); ++edge) {
            unsigned target = block.successors[edge];
            if (block.guard == Guard::Present &&
                ((state[block.slot] != knownNull) != (edge == 0))) continue;
            Item next{target, current};
            if (block.guard == Guard::Replace) {
                if (edge == 0) {
                    retireViews(next.second.bindings, block.slot);
                    next.second.bindings[block.destination] = state[block.slot];
                    next.second.extents[block.destination] = extentValue(p, current, block.extent);
                    next.second.bindings[block.slot] = empty;
                    next.second.extents[block.slot] = unknownExtent;
                } else {
                    next.second.bindings[block.destination] = knownNull;
                    next.second.extents[block.destination] = unknownExtent;
                }
            }
            if (creates) {
                const int success = block.guard == Guard::TryAlloc ? owning : allocatorTag(block.allocator);
                if (block.guard == Guard::TryAllocSized && edge == 0) {
                    next.second.extents[block.slot] = static_cast<int>(block.extent);
                    next.second.prefixes[block.slot] = 0;
                }
                next.second.bindings[block.slot] = edge == 0 ? success : knownNull;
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
        for (const auto& range : p.ranges) {
            // Program validation established that this endpoint fits sizeBits.
            out << "arith_window " << range.view << ' ' << p.sizeBits << ' '
                << range.offset << ' ' << range.length << ' ' << range.offset + range.length << '\n';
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

Result verifyOwnership(const Program& p) {
    return analyze(p, nullptr);
}

Result verify(const Program& p) {
    if (p.scalars) return {"CR902", "typed numerical obligations require independent replay"};
    return verifyOwnership(p);
}

Result verifyWithWitness(const Program& p, std::string& witness) {
    witness.clear();
    if (std::any_of(p.slots.begin(), p.slots.end(), [](const Slot& s) {
        return s.kind == Kind::Region || s.kind == Kind::Child;
    })) return {"CR900", "schema outside typed resource witness profile"};
    return analyze(p, &witness);
}

std::string dump(const Program& p) {
    std::ostringstream out;
    out << "crust-ir 1\n";
    if (!p.interfaceLayout.empty())
        out << "interface_result " << p.interfaceLayout << ' ' << p.interfaceMember << ' ' << p.interfaceType << '\n';
    if (p.aggregate) {
        const auto& tree = *p.aggregate;
        out << (tree.mode == PackageMode::Mutate ? "aggregate_mut " : tree.mode == PackageMode::Consume ? "aggregate_drop " : "aggregate_result ") << tree.root << ' '
            << (tree.allocator ? std::to_string(*tree.allocator) : "default");
        for (auto field : tree.fields) out << ' ' << field;
        out << '\n';
        for (const auto& r : tree.extents)
            out << "extent_relation " << r.field << ' ' << r.metadata << ' ' << r.symbol << '\n';
    }
    for (const auto& claim : p.prefixes)
        out << "prefix_result " << claim.owner << ' ' << claim.symbol << ' ' << claim.bytes << '\n';
    writeProjection(out, p);
    if (p.sizeBits) out << "size_bits " << p.sizeBits << '\n';
    for (const auto& literal : p.literals)
        out << "extent_literal " << literal.symbol << ' ' << literal.bytes << '\n';
    for (const auto& range : p.ranges)
        out << "view_range " << range.view << ' ' << range.offset << ' ' << range.length
            << (range.exclusive ? " exclusive" : " shared") << '\n';
    if (p.scalars) writeScalarDeclarations(out,*p.scalars);
    for (unsigned n = 0; n < p.slots.size(); ++n)
        out << "slot " << n << ' ' << kindName(p.slots[n].kind) << '\n';
    for (unsigned n = 0; n < p.blocks.size(); ++n) {
        out << "block " << n << '\n';
        for (const auto& i : p.blocks[n].instructions) {
            out << "  " << name(i.op);
            if (i.op != Op::ExportNull) out << ' ' << i.a;
            if (binary(i.op)) out << ' ' << i.b;
            out << " @" << i.line << '\n';
        }
        if (p.blocks[n].unreachable) { out << "  unreachable\n"; continue; }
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
            if (block.guard == Guard::Replace)
                out << "  try_replace " << block.slot << ' ' << block.destination << ' ' << block.allocator << ' ' << block.extent;
            else if (block.guard == Guard::TryAllocSized)
                out << "  try_alloc_sized " << block.slot << ' ' << block.allocator << ' ' << block.extent;
            else if (block.guard == Guard::TryAllocWith)
                out << "  try_alloc_with " << block.slot << ' ' << block.allocator;
            else
                out << (block.guard == Guard::TryAlloc ? "  try_alloc " : "  present ") << block.slot;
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
