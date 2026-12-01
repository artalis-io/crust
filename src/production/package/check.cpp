#include "package.hpp"
#include "link.hpp"

#include <iostream>
#include <sstream>

using namespace crust::package;

namespace {
bool words(const std::string& line, const char* opcode, std::vector<std::string>& result, size_t count) {
    std::istringstream fields(line);
    std::string token;
    result.clear();
    if (!(fields >> token) || token != opcode) return false;
    while (fields >> token) result.push_back(token);
    return result.size() == count;
}

int malformed() {
    std::cerr << "CR809: malformed or oversized package evidence\n";
    return 2;
}
}

int main(int argc, char** argv) {
    bool client = argc == 2 && std::string(argv[1]) == "--client";
    if (argc != 1 && !client) return malformed();
    // The input is bounded before line parsing to contain malformed records.
    std::string bytes(client ? 1024*1024+1 : 65537, '\0');
    std::cin.read(bytes.data(), static_cast<std::streamsize>(bytes.size()));
    if (std::cin.bad() || std::cin.gcount() == static_cast<std::streamsize>(bytes.size())) return malformed();
    bytes.resize(static_cast<size_t>(std::cin.gcount()));
    std::istringstream input(bytes);
    if (client) {
        try {
            auto error = checkLinkedClient(input);
            if (!error.empty()) { std::cerr << "CR827: " << error << '\n'; return 1; }
        } catch (const std::invalid_argument&) { return malformed(); }
        std::cout << "verified\n";
        return 0;
    }
    Layout expected, installed, recovered;
    std::vector<std::string> tokens;
    std::string line;
    auto readLayout = [&](const char* opcode, Layout& out) {
        if (!std::getline(input,line) || !words(line,opcode,tokens,4)) return false;
        out = {tokens[0],tokens[1],tokens[2],tokens[3]};
        return true;
    };
    if (!readLayout("layout",expected) || !readLayout("installed",installed) ||
        !readLayout("recovered",recovered)) return malformed();
    Payload witness{expected,{}};
    std::vector<Allocation> releases;
    while (std::getline(input,line)) {
        if (releases.empty() && words(line,"owns",tokens,3))
            witness.releaseOrder.push_back({tokens[0],tokens[1],tokens[2]});
        else if (words(line,"release",tokens,3))
            releases.push_back({tokens[0],tokens[1],tokens[2]});
        else return malformed();
    }
    Registry registry;
    if (auto error = registry.admit("producer",witness,installed,recovered,releases); !error.empty()) {
        std::cerr << error << '\n';
        return 1;
    }
    std::cout << "verified\n";
    return 0;
}
