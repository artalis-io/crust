// Trace driver for the finite-domain differential campaign. The primitive
// replacement contract gives the transaction a fresh logical allocation even
// when the external allocator happens to return the same numerical address.
#include <iostream>
#include <sstream>
#include <string>

namespace {
enum class Mode { sealed, shared, opened };

struct Package {
    Mode mode = Mode::sealed;
    unsigned allocator = 7;
    unsigned generation = 0;
    unsigned installed = 0;
    unsigned extent = 2;
    unsigned capacity = 2;
    unsigned used = 1;
    unsigned limit = 4;

    bool valid() const {
        return installed == generation && capacity == extent && extent > 0 &&
            used <= capacity && (limit == 0 || used <= limit);
    }

    bool apply(const std::string& token) {
        if (token == "open" || token == "lend") {
            if (mode != Mode::sealed || !valid()) return false;
            mode = token == "open" ? Mode::opened : Mode::shared;
            return true;
        }
        if (token == "end") {
            if (mode != Mode::shared) return false;
            mode = Mode::sealed;
            return true;
        }
        if (mode != Mode::opened) return false;
        if (token == "ok" || token == "err") {
            if (!valid()) return false;
            mode = Mode::sealed;
            return true;
        }
        if (token == "install") {
            installed = generation;
            return true;
        }
        std::istringstream args(token);
        char kind;
        if (!(args >> kind)) return false;
        unsigned n;
        if (!(args >> n)) return false;
        if (kind == 'c' || kind == 'u') {
            if (!args.eof()) return false;
            if (kind == 'c') capacity = n;
            else used = n;
            return true;
        }
        if (kind != 'r' && kind != 'f') return false;
        char separator;
        unsigned old_extent, new_extent;
        if (!(args >> separator) || separator != ',' || !(args >> old_extent) ||
            !(args >> separator) || separator != ',' || !(args >> new_extent) ||
            !args.eof()) return false;
        if (n != allocator || old_extent != extent || new_extent == 0 ||
            installed != generation) return false;
        if (kind == 'r') {
            ++generation;
            extent = new_extent;
        }
        return true;
    }

    void observe() const {
        std::cout << static_cast<unsigned>(mode) << ',' << allocator << ',' << generation
                  << ',' << installed << ',' << extent << ',' << capacity << ',' << used
                  << ',' << limit;
    }
};
}

int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        // Bound the input trace so the generation counter cannot wrap.
        if (line.size() > 4096) return 2;
        std::istringstream ops(line);
        Package state;
        std::string op;
        bool first = true;
        while (ops >> op) {
            if (!first) std::cout << ';';
            first = false;
            if (!state.apply(op)) {
                std::cout << "reject";
                break;
            }
            state.observe();
        }
        std::cout << '\n';
    }
}
