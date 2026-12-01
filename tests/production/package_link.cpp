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
}
