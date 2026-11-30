#pragma once
#include <string>
#include <vector>

namespace crust {
enum class Kind { Owner, Loan, Region, Child, Allocator };
struct Slot { std::string name; Kind kind; };
enum class Op { Alloc, Move, Destroy, Shared, Exclusive, End, Read, Write, RegionAlloc, Reset, DestroyWith, Export, ExportWith, ExportNull };
struct Instruction {
    Op op;
    unsigned a; // operand, or source for binary operations
    unsigned b = 0; // destination
    unsigned line = 0;
};
enum class Guard { None, TryAlloc, Present, TryAllocWith };
struct Block {
    std::vector<Instruction> instructions;
    std::vector<unsigned> successors; // empty = normal return
    Guard guard = Guard::None;
    unsigned slot = 0;
    unsigned line = 0;
    unsigned allocator = 0; // immutable allocator parameter for TryAllocWith
};
struct Program {
    std::vector<Slot> slots;
    std::vector<Block> blocks;
    // Nonempty together for an owning interface result. Spelling is scoped to one TU.
    std::string interfaceLayout = {};
    std::string interfaceMember = {};
    std::string interfaceType = {};
};
struct Result {
    std::string code; // empty = accepted, CR9xx = unsupported
    std::string message;
    unsigned line = 0;
};
Result verify(const Program&);
std::string dump(const Program&);
}
