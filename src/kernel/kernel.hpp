#pragma once
#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace crust {
enum class Kind { Owner, Loan, Region, Child, Allocator, Symbol, Extent, View };
struct Slot { std::string name; Kind kind; };
enum class Op { Alloc, Move, Destroy, Shared, Exclusive, End, Read, Write, RegionAlloc, Reset, DestroyWith, Export, ExportWith, ExportNull, ExportAggregate, ExtentSet, ViewBind, ViewPark, ViewResume, InitBytes, ScalarEval, ScalarStore, ScalarLoad };
struct Instruction {
    Op op;
    unsigned a; // operand, or source for binary operations
    unsigned b = 0; // destination
    unsigned line = 0;
};
enum class Guard { None, TryAlloc, Present, TryAllocWith, Replace, TryAllocSized };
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
    std::optional<unsigned> byteTerm = {};
    std::optional<ScalarBranch> scalarBranch = {};
    bool unreachable = false;
    bool positiveRequest = false; // Typed nullable creation primitive precondition.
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
    PackageMode mode = PackageMode::Construct;
    std::vector<ExtentRelation> extents = {};
};
struct PrefixResult {
    unsigned owner;
    unsigned symbol;
    std::uint64_t bytes;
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
struct Program {
    std::vector<Slot> slots;
    std::vector<Block> blocks;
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
};
struct Result {
    std::string code; // empty = accepted, CR9xx = unsupported
    std::string message;
    unsigned line = 0;
};
Result verify(const Program&);
// Resource judgment conditional on any supplied scalar pruning claims.
Result verifyOwnership(const Program&);
Result verifyWithWitness(const Program&, std::string& witness);
std::string dump(const Program&);
}
