#include "link.hpp"
#include "package.hpp"

#include <charconv>
#include <cstdint>
#include <limits>
#include <sstream>

namespace crust::package {
namespace {
using Words = std::vector<std::string>;
Words next(std::istream& in) {
    std::string line;
    if (!std::getline(in,line)) return {};
    std::istringstream fields(line);
    Words result;
    for (std::string w; fields >> w;) result.push_back(w);
    return result;
}
bool is(const Words& w, const char* op, size_t n) {
    return w.size()==n+1 && w.front()==op;
}
bool number(const std::string& w, unsigned& n) {
    auto end = w.data()+w.size();
    auto [ptr,ec] = std::from_chars(w.data(),end,n);
    return !w.empty() && ptr==end && ec==std::errc() && n<=128;
}

std::string addFactory(Registry& reg, const std::string& factory, std::istream& input) {
    auto layout = next(input), installed = next(input), recovered = next(input);
    if (!is(layout,"layout",4) || !is(installed,"installed",4) || !is(recovered,"recovered",4))
        return "invalid producer evidence header";
    auto asLayout = [](const Words& w){ return Layout{w[1],w[2],w[3],w[4]}; };
    Payload witness{asLayout(layout),{}};
    std::vector<Allocation> observed;
    Words w;
    while (!is(w=next(input),"end_factory",0)) {
        if (observed.empty() && is(w,"owns",3)) witness.releaseOrder.push_back({w[1],w[2],w[3]});
        else if (is(w,"release",3)) observed.push_back({w[1],w[2],w[3]});
        else return "malformed linked allocation event";
    }
    return reg.admit(factory,witness,asLayout(installed),asLayout(recovered),observed);
}

bool extent(const std::string& word, uint64_t& result) {
    const auto end = word.data() + word.size();
    const auto parsed = std::from_chars(word.data(), end, result);
    return parsed.ec == std::errc() && parsed.ptr == end;
}

std::string transition(Client& c, const Registry& reg, const Words& w,
                       std::vector<uint64_t>& bounds, uint64_t maximum) {
    unsigned a=0, b=0;
    if (is(w,"live",2) || is(w,"null",2)) {
        if (number(w[2],a)) {
            auto err = c.acquire(reg,w[1],a,w[0]=="live");
            if (err.empty()) bounds[a] = 0;
            return err;
        }
    } else if (w.size()>=2 && number(w[1],a)) {
        if (is(w,"append",3) && maximum && c.canMutate(a)) {
            uint64_t count, expected;
            if (!extent(w[2],count) || !extent(w[3],expected) ||
                count > maximum - bounds[a] || bounds[a] + count != expected)
                return "public method byte bound disagrees with lowering";
            bounds[a] = expected;
            return {};
        }
        if (is(w,"exclusive",1) && c.canMutate(a)) return {};
        if (is(w,"present",1) && c.owns(a)) return {};
        if (is(w,"absent",1) && c.isNull(a)) return {};
        if (is(w,"end",1)) return c.end(a);
        if (is(w,"consume",1)) return c.consume(a);
        if (w.size()==3 && number(w[2],b)) {
            if (w[0]=="move") {
                auto err = c.move(a,b);
                if (err.empty()) bounds[b] = bounds[a];
                return err;
            }
            if (w[0]=="borrow") return c.borrow(a,b);
        }
    }
    return "invalid client instruction or presence predicate";
}

std::string snapshot(const Client& c, unsigned owners, unsigned loans) {
    std::string result;
    for (unsigned i=0;i<owners;++i)
        result += c.owns(i) ? 'L' : c.isNull(i) ? 'N' : '-';
    result += '/';
    for (unsigned i=0;i<loans;++i) {
        if (i) result += ',';
        auto owner = c.origin(i);
        result += owner ? std::to_string(*owner) : "-";
    }
    return result;
}
}

std::string checkLinkedClient(std::istream& input) {
    Registry reg;
    Words w = next(input);
    unsigned witnesses = 0, paths = 0, owners, loans;
    while (is(w,"factory",1)) {
        if (++witnesses > 1024) return "producer witness budget exceeded";
        if (auto err=addFactory(reg,w[1],input); !err.empty()) return err;
        w=next(input);
    }
    if (!witnesses || (!is(w,"client",3) && !is(w,"client",4)) || !number(w[2],owners) || !number(w[3],loans))
        return "invalid linked client schema";
    uint64_t maximum = 0;
    if (w.size() == 5) {
        if (w[4] == "32") maximum = std::numeric_limits<uint32_t>::max();
        else if (w[4] == "64") maximum = std::numeric_limits<uint64_t>::max();
        else return "unsupported byte-bound width";
    }
    const std::string iface = w[1];
    w=next(input);
    while (is(w,"path",0)) {
        if (++paths>256) return "client path budget exceeded";
        Client c(iface,owners,loans);
        std::vector<uint64_t> bounds(owners);
        while (!is(w=next(input),"return",0)) {
            if (w.size()<2) return "missing post-state on client instruction";
            auto expected=w.back();
            w.pop_back();
            if (auto err=transition(c,reg,w,bounds,maximum); !err.empty()) return err;
            if (expected != snapshot(c,owners,loans)) return "abstract client transition disagrees with lowering";
        }
        if (!c.complete()) return "normal return leaves a live capability";
        w=next(input);
    }
    if (paths==0 || !is(w,"complete",0) || input.peek()!=std::istream::traits_type::eof())
        return "invalid linked client termination";
    return {};
}
}
