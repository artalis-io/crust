#include "kernel.hpp"

#include <algorithm>
#include <deque>
#include <map>
#include <sstream>
#include <utility>

namespace crust {
namespace {
// Each live identity has exactly one owner. During transfer it takes its
// destination owner's canonical name. Transfer requires all loans released.
using State = std::vector<int>;
constexpr int empty = 0;
constexpr int owning = 1;
constexpr int knownNull = -1; // negative loan targets start at -2
bool vacant(int binding) { return binding == empty || binding == knownNull; }
constexpr unsigned maxSlots = 128;
constexpr unsigned maxStates = 8192;

// Owner provenance lies above every loan target and region parent link.
constexpr int firstAllocatorTag = static_cast<int>(2 * maxSlots + 2);
int allocatorTag(unsigned parameter) { return firstAllocatorTag + static_cast<int>(parameter); }

bool binary(Op op) {
    return op == Op::Move || op == Op::Shared || op == Op::Exclusive || op == Op::RegionAlloc || op == Op::DestroyWith || op == Op::ExportWith;
}
const char* name(Op op) {
    switch (op) {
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
    }
    return "invalid";
}
bool accepts(Op op, Kind a, Kind b) {
    switch (op) {
    case Op::Alloc: case Op::Destroy: return a == Kind::Owner || a == Kind::Region;
    case Op::Move: return (a == Kind::Owner || a == Kind::Region) && a == b;
    case Op::Shared: case Op::Exclusive: return (a == Kind::Owner || a == Kind::Child) && b == Kind::Loan;
    case Op::End: return a == Kind::Loan;
    case Op::Read: case Op::Write: return a == Kind::Owner || a == Kind::Child || a == Kind::Loan;
    case Op::RegionAlloc: return a == Kind::Region && b == Kind::Child;
    case Op::Reset: return a == Kind::Region;
    case Op::DestroyWith: case Op::ExportWith: return a == Kind::Owner && b == Kind::Allocator;
    case Op::Export: return a == Kind::Owner;
    case Op::ExportNull: return false; // no slot operands
    }
    return false;
}
bool exports(Op op) {
    return op == Op::Export || op == Op::ExportWith || op == Op::ExportNull;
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
Result validate(const Program& p) {
    if (p.blocks.empty() || p.blocks.size() > 8192 || p.slots.size() > maxSlots)
        return {"CR900", "invalid or oversized program"};
    const bool hasInterface = !p.interfaceLayout.empty() || !p.interfaceMember.empty() || !p.interfaceType.empty();
    if (hasInterface && (!identifier(p.interfaceLayout) || !identifier(p.interfaceMember) ||
                         !identifier(p.interfaceType) || p.interfaceLayout == p.interfaceType))
        return {"CR900", "invalid owning interface layout"};
    // Every nonnull result has one allocator contract for its future consumer.
    int returnedFamily = empty;
    for (const auto& s : p.slots)
        if (s.kind < Kind::Owner || s.kind > Kind::Allocator)
            return {"CR900", "unknown slot kind"};
    for (const auto& block : p.blocks) {
        if (block.guard != Guard::None &&
            ((block.guard != Guard::TryAlloc && block.guard != Guard::Present && block.guard != Guard::TryAllocWith) ||
             block.successors.size() != 2 || block.slot >= p.slots.size() ||
             p.slots[block.slot].kind != Kind::Owner))
            return {"CR900", "invalid guarded terminator", block.line};
        if (block.guard == Guard::TryAllocWith &&
            (block.allocator >= p.slots.size() || p.slots[block.allocator].kind != Kind::Allocator))
            return {"CR900", "expected allocator parameter", block.line};
        for (unsigned target : block.successors)
            if (target >= p.blocks.size()) return {"CR900", "invalid branch target"};
        for (const auto& i : block.instructions) {
            if (exports(i.op)) {
                if (!hasInterface || &i != &block.instructions.back() || !block.successors.empty())
                    return {"CR900", "interface export must terminate a returning block", i.line};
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
Result step(const Program& p, const Instruction& i, State& state) {
    if (i.op == Op::ExportNull) return {};
    auto error = [&](const char* code, const char* why) {
        return Result{code, p.slots[i.a].name + " " + why, i.line};
    };
    int& binding = state[i.a];
    if (i.op == Op::Alloc) {
        if (!vacant(binding)) return error("CR002", "would lose existing ownership");
        binding = owning;
        return {};
    }
    if (binding == knownNull) return error("CR005", "is null on this path");
    if (!binding) return error("CR001", "has no live permission on this path");
    if (i.op == Op::End) {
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
        if (i.op == Op::Write && binding > 0) return error("CR003", "is shared");
        return {};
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
        binding = empty;
        return {};
    }
    if (binary(i.op) && !vacant(state[i.b]))
        return {"CR002", p.slots[i.b].name + " already holds a permission", i.line};
    switch (i.op) {
    case Op::Move: state[i.b] = binding; binding = empty; break;
    case Op::Shared: state[i.b] = id; break;
    case Op::Exclusive: state[i.b] = -id; break;
    case Op::Read: case Op::Write: break;
    default: return error("CR900", "invalid ownership operation");
    }
    return {};
}
}
Result verify(const Program& p) {
    Result schema = validate(p);
    if (!schema.code.empty()) return schema;
    using Item = std::pair<unsigned, State>;
    Item entry{0, State(p.slots.size(), empty)};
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
        auto [index, state] = std::move(queue.front());
        queue.pop_front();
        const auto witness = seen.at({index,state});
        const auto& block = p.blocks[index];
        for (const auto& i : block.instructions) {
            auto result = step(p, i, state);
            if (!result.code.empty()) return explain(std::move(result),witness);
        }
        if (block.successors.empty()) {
            if (!p.interfaceLayout.empty() &&
                (block.instructions.empty() || !exports(block.instructions.back().op)))
                return explain({"CR007", "missing owning interface return"}, witness);
            for (unsigned n = 0; n < state.size(); ++n)
                if (!vacant(state[n])) return explain({"CR004", p.slots[n].name + " remains live at return"},witness);
        }
        const bool creates = block.guard == Guard::TryAlloc || block.guard == Guard::TryAllocWith;
        if (creates && !vacant(state[block.slot]))
            return explain({"CR002", p.slots[block.slot].name + " already owns a resource", block.line}, witness);
        if (block.guard == Guard::Present && state[block.slot] == empty)
            return explain({"CR001", p.slots[block.slot].name + " has no initialized pointer to test", block.line}, witness);
        for (size_t edge = 0; edge < block.successors.size(); ++edge) {
            unsigned target = block.successors[edge];
            if (block.guard == Guard::Present &&
                ((state[block.slot] != knownNull) != (edge == 0))) continue;
            Item next{target, state};
            if (creates) {
                const int success = block.guard == Guard::TryAllocWith ? allocatorTag(block.allocator) : owning;
                next.second[block.slot] = edge == 0 ? success : knownNull;
            }
            if (!seen.emplace(next,witnesses.size()).second) continue;
            witnesses.push_back({target,witness});
            if (seen.size() > maxStates) return {"CR901", "reachable state limit exceeded"};
            queue.push_back(std::move(next));
        }
    }
    return {};
}

std::string dump(const Program& p) {
    std::ostringstream out;
    out << "crust-ir 1\n";
    if (!p.interfaceLayout.empty())
        out << "interface_result " << p.interfaceLayout << ' ' << p.interfaceMember << ' ' << p.interfaceType << '\n';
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
        const auto& successors = p.blocks[n].successors;
        if (p.blocks[n].guard == Guard::None) out << (successors.empty() ? "  return" : "  edges");
        else {
            const auto& block = p.blocks[n];
            if (block.guard == Guard::TryAllocWith)
                out << "  try_alloc_with " << block.slot << ' ' << block.allocator;
            else
                out << (block.guard == Guard::TryAlloc ? "  try_alloc " : "  present ") << block.slot;
            out << " @" << block.line;
        }
        for (unsigned target : successors) out << ' ' << target;
        out << '\n';
    }
    return out.str();
}
}
