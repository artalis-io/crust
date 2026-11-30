#include "package.hpp"
#include <iostream>
#include <sstream>

using namespace crust::package;

namespace {
bool trace(const Registry& registry, std::istream& ops, const char* separator) {
    Client client("I",2,1);
    if (!client.acquire(registry,"create",0).empty()) return false;
    bool first = true;
    for (std::string op; ops >> op;) {
        if (!first) std::cout << separator;
        first = false;
        std::string error;
        if (op == "m01") error = client.move(0,1);
        else if (op == "m10") error = client.move(1,0);
        else if (op == "end") error = client.end(0);
        else if (op == "b0" || op == "b1") error = client.borrow(op.back()-'0',0);
        else if (op == "r0" || op == "r1") error = client.read(op.back()-'0');
        else if (op == "d0" || op == "d1") error = client.consume(op.back()-'0');
        else error = "unknown op";
        if (!error.empty()) { std::cout << "reject"; return false; }
        const auto loan = client.origin(0);
        std::cout << client.owns(0) << ' ' << client.owns(1) << ' '
                  << (loan ? static_cast<int>(*loan) : -1);
    }
    return true;
}
}

int main(int argc, char** argv) {
    Layout l{"I","A","base","A.drop"};
    Payload p{l,{{"child","arena","n"},{"root","arena","sizeof(A)"}}};
    Registry registry;
    if (!registry.admit("create",p,l,l,p.releaseOrder).empty()) return 2;
    if (argc == 2 && std::string(argv[1]) == "--batch") {
        for (std::string line; std::getline(std::cin,line);) {
            std::istringstream ops(line);
            trace(registry,ops,";");
            std::cout << '\n';
        }
        return 0;
    }
    std::stringstream ops;
    for (int i = 1; i < argc; ++i) ops << argv[i] << ' ';
    bool ok = trace(registry,ops,"\n");
    std::cout << '\n';
    return ok ? 0 : 1;
}
