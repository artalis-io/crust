#include "package.hpp"
#include "link.hpp"
#include <sstream>

#include <cstdlib>
#include <iostream>

using namespace crust::package;
namespace {
void expect(const std::string& result, bool ok, int line) {
    if (result.empty() != ok) {
        std::cerr << "unexpected package verdict at " << line << ": " << result << '\n';
        std::exit(1);
    }
}
#define ALLOW(test) expect((test),true,__LINE__)
#define DENY(test) expect((test),false,__LINE__)
}

int main() {
    Registry registry;
    Layout first{"I","X","base","impl-1.drop"};
    Layout other{"I","Y","base","impl-2.drop"};
    Payload x{first,{{"x.payload","inputAllocator","cap@3"},{"x","inputAllocator","sizeof(X)"}}};
    Payload y{other,{{"y","inputAllocator","sizeof(Y)"}}};
    ALLOW(registry.admit("factory1",x,first,first,x.releaseOrder));
    ALLOW(registry.admit("factory2",y,other,other,y.releaseOrder));
    DENY(registry.admit("factory1",y,other,other,y.releaseOrder));
    DENY(checkSeal(x,other));
    DENY(checkDestructor(x,other,x.releaseOrder));
    DENY(checkDestructor(x,first,{}));
    auto releases = x.releaseOrder;
    std::swap(releases[0],releases[1]);
    DENY(checkDestructor(x,first,releases));
    for (const Allocation& bad :
         std::vector<Allocation>{{"x.base","inputAllocator","cap@3"},
                                 {"x.payload","otherAllocator","cap@3"},
                                 {"x.payload","inputAllocator","cap@4"}}) {
        releases = x.releaseOrder;
        releases[0] = bad;
        DENY(checkDestructor(x,first,releases));
    }
    auto duplicate = x;
    duplicate.releaseOrder.push_back(x.releaseOrder.back());
    DENY(checkSeal(duplicate,first));

    // Client chooses only the common interface and registered factory identity.
    for (const std::string name : {"factory1","factory2"}) {
        Client c("I",2,2);
        DENY(c.acquire(registry,"missing",0));
        ALLOW(c.acquire(registry,name,0));
        DENY(c.acquire(registry,name,0));
        ALLOW(c.borrow(0,0));
        ALLOW(c.borrow(0,1));
        DENY(c.consume(0));
        DENY(c.move(0,1));
        ALLOW(c.end(0));
        ALLOW(c.readLoan(1));
        DENY(c.readLoan(0));
        DENY(c.consume(0));
        ALLOW(c.end(1));
        ALLOW(c.move(0,1));
        DENY(c.read(0));
        ALLOW(c.consume(1));
        DENY(c.consume(1));
        if (!c.complete()) return 1;
    }
    const std::string witness =
        "factory create_I\n"
        "layout I X base drop\ninstalled I X base drop\nrecovered I X base drop\n"
        "owns child a n\nowns root a sizeX\nrelease child a n\nrelease root a sizeX\nend_factory\n"
        "client I 2 1\npath\n";
    auto checkPath = [&](const std::string& ops) {
        std::istringstream stream(witness + ops + "return\ncomplete\n");
        return checkLinkedClient(stream);
    };
    ALLOW(checkPath("null create_I 0 N-/-\nabsent 0 N-/-\n"));
    ALLOW(checkPath("live create_I 0 L-/-\nmove 0 1 -L/-\nborrow 1 0 -L/1\nend 0 -L/-\nconsume 1 --/-\n"));
    DENY(checkPath("live unknown 0 L-/-\n"));
    DENY(checkPath("live create_I 0 N-/-\n"));
    DENY(checkPath("null create_I 0 N-/-\npresent 0 N-/-\n"));
    DENY(checkPath("live create_I 0 L-/-\nconsume 0 --/-\nconsume 0 --/-\n"));
    DENY(checkPath("live create_I 0 L-/-\n"));
    auto budget = witness;
    budget.replace(budget.find("client I 2 1"), 12, "client I 2 1 32");
    auto replayBudget = [&](const std::string& last) {
        std::istringstream in(budget + "live create_I 0 L-/-\nappend 0 4294967294 4294967294 L-/-\n"
                              "move 0 1 -L/-\n" + last + "consume 1 --/-\nreturn\ncomplete\n");
        return checkLinkedClient(in);
    };
    ALLOW(replayBudget("append 1 1 4294967295 -L/-\n"));
    DENY(replayBudget("append 1 1 1 -L/-\n"));
    DENY(replayBudget("append 1 2 4294967296 -L/-\n"));
    Client bad("other",1,1);
    DENY(bad.acquire(registry,"factory1",0));
}
