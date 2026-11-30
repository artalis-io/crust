#include "kernel.hpp"
#include "reader.hpp"
#include <cstdlib>
#include <iostream>
#include <sstream>
using namespace crust;

static void check(std::vector<Instruction> ops, const std::string& expected) {
    Program p{{{"old",Kind::Region},{"new",Kind::Region},{"a",Kind::Child},
               {"b",Kind::Child},{"reader",Kind::Loan}}, {{std::move(ops),{}}}};
    std::istringstream text(dump(p));
    Program decoded;
    if (!parse(text,decoded).code.empty() || verify(decoded).code != expected) {
        std::cerr << dump(p) << "expected " << expected << ", got " << verify(decoded).code << '\n';
        std::exit(1);
    }
}

int main() {
    Instruction create{Op::Alloc,0}, child{Op::RegionAlloc,0,2}, other{Op::RegionAlloc,0,3};
    Instruction read{Op::Read,2}, borrow{Op::Shared,2,4}, writeB{Op::Write,3};
    Instruction end{Op::End,4}, reset{Op::Reset,0}, destroy{Op::Destroy,0};
    check({create,child,reset,read}, "CR001");
    check({create,child,destroy,read}, "CR001");
    check({create,child,reset,child,read,destroy}, "");
    check({create,child,borrow,reset}, "CR003");
    check({create,child,borrow,destroy}, "CR003");
    check({create,child,other,borrow,writeB,end,destroy}, "");
    check({create,child,child}, "CR002");
    check({create,child,{Op::Destroy,2}}, "CR900");
    check({create,child,borrow,{Op::Move,0,1},{Op::Read,4},end,{Op::Destroy,1}}, "");
    check({create,child,{Op::Move,0,1},reset}, "CR001");
    check({create,child}, "CR004");
    // Reusing the old region slot after transfer must not reconnect it to
    // children or loans that moved with the original region.
    Instruction moveArena{Op::Move,0,1}, retireMoved{Op::Destroy,1};
    check({create,child,borrow,moveArena,create,other,reset,
           {Op::Read,4},end,retireMoved,destroy}, "");
    check({create,child,borrow,moveArena,create,other,reset,
           retireMoved}, "CR003");
    check({create,child,moveArena,create,other,retireMoved,read}, "CR001");
    check({create,child,moveArena,create,other,retireMoved,writeB,destroy}, "");
}
