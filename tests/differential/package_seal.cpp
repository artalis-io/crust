// Bounded differential adapter. All lifecycle judgments come from Registry.
#include "package.hpp"

#include <iostream>
#include <string>
#include <vector>

int main() {
    using namespace crust::package;
    unsigned alias, target, reversed, count, childDomain, childExtent, parentDomain, parentExtent;
    while (std::cin >> alias >> target >> reversed >> count
                    >> childDomain >> childExtent >> parentDomain >> parentExtent) {
        const Layout layout{"public", "concrete", "first_member", "drop0"};
        Layout installed = layout;
        installed.destructor = "drop" + std::to_string(target);
        const Allocation child{alias ? "parent" : "child", "A1", "symbol1"};
        const Allocation parent{"parent", "A2", "literal128"};
        const Payload witness{layout, {child, parent}};
        const Allocation first{child.base, "A" + std::to_string(childDomain),
                               "symbol" + std::to_string(childExtent)};
        const Allocation second{parent.base, "A" + std::to_string(parentDomain),
                                "literal" + std::to_string(parentExtent)};
        std::vector<Allocation> release;
        for (unsigned i = 0; i < count && i < 3; ++i)
            release.push_back((i == 0) != (reversed != 0) ? first : second);
        Registry registry;
        const auto error = registry.admit("factory", witness, installed, layout, release);
        std::cout << (error.empty() ? "accept" : "reject") << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
