#include "kernel.hpp"
#include "reader.hpp"
#include <cstdlib>
#include <iostream>
#include <sstream>
using namespace crust;

void expect(std::string code, std::vector<Block> blocks, bool interfaceResult = false) {
  Program p{{{"x", Kind::Owner},
             {"y", Kind::Owner},
             {"s", Kind::Loan},
             {"t", Kind::Loan},
             {"pool", Kind::Allocator},
             {"other", Kind::Allocator}},
            blocks};
  if (interfaceResult) {
    p.interfaceLayout = "Wrapper";
    p.interfaceMember = "base";
    p.interfaceType = "View";
  }
  auto result = verify(p);
  Program copy;
  std::istringstream input(dump(p));
  if (!parse(input, copy).code.empty() || dump(copy) != dump(p) ||
      verify(copy).code != result.code)
    std::exit(2);
  if (result.code != code) {
    std::cerr << dump(p) << "expected [" << code << "] got " << result.code
              << ' ' << result.message << '\n';
    std::exit(1);
  }
}
static void canonicalBoundary() {
  const std::string text =
      "crust-ir 1\nnullable_shared 0 0 0 1 int 32 32 0\nslot 0 loan\n"
      "block 0\n  present 0 @1 1 2\nblock 1\n  read_field 0 0 1 int 32 32 @2\n"
      "  return_value 1 0\nblock 2\n  return_int 0\n";
  Program p;
  std::istringstream input(text);
  if (!parse(input,p).code.empty() || dump(p) != text || verify(p).code != "CR902")
    std::exit(3);
  auto reject = [](const Program& bad) {
    std::string witness;
    if (!dump(bad).empty() || verifyOwnership(bad).code != "CR900" ||
        verifyWithWitness(bad,witness).code != "CR900" || !witness.empty())
      std::exit(4);
  };
  auto bad = p;
  bad.blocks[1].instructions[0].op = Op::Destroy;
  reject(bad);
  bad = p;
  bad.blocks[0].scalarReturn = std::int64_t{0};
  reject(bad);
  bad = p;
  bad.blocks[1].instructions[0].projection.reset();
  reject(bad);
  bad = p;
  bad.blocks[2].scalarReturn = DefinitionSite{2,0}; // Definition from the other branch.
  reject(bad);
  bad = p;
  bad.blocks[2].scalarReturn = std::int64_t{1} << 36;
  reject(bad);
  bad = p;
  bad.blocks[0].positiveRequest = true;
  reject(bad);
}

int main() {
  canonicalBoundary();
  Instruction alloc{Op::Alloc, 0}, move{Op::Move, 0, 1}, drop{Op::Destroy, 0},
      dropY{Op::Destroy, 1};
  Instruction s{Op::Shared, 0, 2}, t{Op::Shared, 0, 3}, ex{Op::Exclusive, 0, 2};
  Instruction endS{Op::End, 2}, endT{Op::End, 3}, write{Op::Write, 0},
      writeS{Op::Write, 2};
  Instruction read{Op::Read, 0}, readS{Op::Read, 2};
  expect("", {{{alloc, move, alloc, drop, dropY}, {}}});
  expect("CR001", {{{alloc, move, read}, {}}});
  expect("CR001", {{{alloc, drop, drop}, {}}});
  expect("CR002", {{{alloc, alloc}, {}}});
  expect("CR002", {{{alloc, {Op::Alloc, 1}, move}, {}}});
  expect("CR004", {{{alloc}, {}}});
  expect("", {{{alloc, s, t, read, readS, endT, endS, drop}, {}}});
  expect("", {{{alloc, ex, writeS, endS, drop}, {}}});
  for (auto conflict : {drop, move, write, ex, writeS})
    expect("CR003", {{{alloc, s, conflict}, {}}});
  for (auto conflict : {read, write, t, drop, ex})
    expect("CR003", {{{alloc, ex, conflict}, {}}});
  expect("CR001", {{{alloc, s, endS, readS}, {}}});
  expect("CR001", {{{alloc}, {1, 2}}, {{drop}, {2}}, {{read, drop}, {}}});
  expect("",
         {{{alloc}, {1, 2}}, {{move, dropY}, {3}}, {{drop}, {3}}, {{}, {}}});
  expect("", {{{alloc}, {1}}, {{move, alloc, dropY}, {1, 2}}, {{drop}, {}}});
  expect("CR002", {{{alloc}, {0}}});
  expect("", {{{}, {}}, {{drop}, {}}});
  expect("CR900", {{{}, {}}, {{{Op::End, 0}}, {}}});
  expect("CR900", {{{}, {1}}});
  Block attempt{{}, {1, 1}, Guard::TryAlloc, 0};
  Block test{{}, {2, 3}, Guard::Present, 0};
  expect("", {attempt, test, {{drop}, {}}, {{}, {}}});
  expect("", {attempt, test, {{drop}, {}}, {{alloc, drop}, {}}});
  expect("", {attempt,
              test,
              {{drop}, {}},
              {{{Op::Alloc, 1}, {Op::Move, 1, 0}, drop}, {}}});
  expect("", {attempt, test, {{drop}, {}}, {{}, {0}}});
  expect("CR004", {attempt, {{}, {}}});
  expect("CR005", {attempt, {{drop}, {}}});
  for (auto invalid : {read, write, move, s, ex, drop})
    expect("CR005", {attempt, test, {{drop}, {}}, {{invalid}, {}}});
  expect("CR001", {{{}, {1, 1}, Guard::Present, 0}, {{}, {}}});
  expect("CR001", {{{alloc, move}, {1, 1}, Guard::Present, 0}, {{}, {}}});
  expect("CR002", {{{alloc}, {1, 1}, Guard::TryAlloc, 0}, {{}, {}}});
  expect("CR900", {{{}, {1, 1}, Guard::TryAlloc, 2}, {{}, {}}});

  Block fromPool{{}, {1, 1}, Guard::TryAllocWith, 0, 42, 4};
  Instruction freePool{Op::DestroyWith, 0, 4}, freeOther{Op::DestroyWith, 0, 5};
  expect("", {fromPool, test, {{freePool}, {}}, {{}, {}}});
  expect("CR006", {fromPool, test, {{freeOther}, {}}, {{}, {}}});
  expect("CR006", {fromPool, test, {{drop}, {}}, {{}, {}}});
  expect("CR006", {{{alloc,freePool}, {}}});
  expect("", {fromPool, test, {{move,{Op::DestroyWith,1,4}}, {}}, {{}, {}}});
  expect("CR006", {fromPool, test, {{move,{Op::DestroyWith,1,5}}, {}}, {{}, {}}});
  expect("CR003", {fromPool, test, {{s,freePool}, {}}, {{}, {}}});
  expect("CR004", {fromPool, test, {{}, {}}, {{}, {}}});
  expect("CR005", {fromPool, test, {{freePool}, {}}, {{freePool}, {}}});
  expect("CR900", {{{}, {1,1}, Guard::TryAllocWith, 0, 42, 99}, {{}, {}}});
  expect("CR900", {{{}, {1,1}, Guard::TryAllocWith, 0, 42, 2}, {{}, {}}});
  expect("CR900", {{{{Op::DestroyWith,0,0}}, {}}});
  expect("CR900", {{{{Op::Read,4}}, {}}});
  // Both paths reach the same slot holding a live resource, with distinct allocator tags.
  expect("CR006", {{{}, {1,2}}, {{}, {3,4}, Guard::TryAllocWith,0,12,4},
                   {{}, {3,4}, Guard::TryAllocWith,0,13,5}, {{freePool}, {}}, {{}, {}}});

  Instruction exportX{Op::Export, 0}, exportNull{Op::ExportNull, 0};
  Instruction exportPool{Op::ExportWith, 0, 4}, exportOther{Op::ExportWith, 0, 5};
  expect("", {{{alloc, exportX}, {}}}, true);
  expect("", {fromPool, test, {{exportPool}, {}}, {{exportNull}, {}}}, true);
  expect("", {{{}, {0}}}, true); // no normal termination
  expect("CR007", {{{}, {}}}, true);
  expect("CR900", {{{alloc, exportX}, {}}}); // void function
  expect("CR900", {{{alloc, exportX, exportNull}, {}}}, true);
  expect("CR900", {{{alloc, exportX}, {1}}, {{exportNull}, {}}}, true);
  expect("CR004", {{{alloc, exportNull}, {}}}, true);
  expect("CR003", {{{alloc, s, exportX}, {}}}, true);
  expect("CR001", {{{alloc, drop, exportX}, {}}}, true);
  expect("CR900", {{{{Op::Export, 2}}, {}}}, true);
  expect("CR005", {fromPool, test, {{exportPool}, {}}, {{exportPool}, {}}}, true);
  expect("CR006", {fromPool, test, {{exportOther}, {}}, {{exportNull}, {}}}, true);
  expect("CR006", {fromPool, test, {{exportX}, {}}, {{exportNull}, {}}}, true);
  expect("CR900", {{{}, {1,2}}, {{exportPool}, {}}, {{exportOther}, {}}}, true);
}
