#include "package.hpp"

#include <algorithm>
#include <set>
#include <stdexcept>
#include <utility>

namespace crust::package {
namespace {
bool validName(const std::string& value) {
    return !value.empty() && value.size() <= 1024 &&
           std::all_of(value.begin(), value.end(), [](unsigned char c) {
               return c > 32 && c < 127;
           });
}
bool same(const Layout& a, const Layout& b) {
    return a.interfaceType == b.interfaceType && a.concreteType == b.concreteType &&
           a.member == b.member && a.destructor == b.destructor;
}
}

std::string checkSeal(const Payload& p, const Layout& installed) {
    const auto& l = p.layout;
    if (!validName(l.interfaceType) || !validName(l.concreteType) ||
        !validName(l.member) || !validName(l.destructor) || l.interfaceType == l.concreteType)
        return "CR810: invalid first-member layout or callback identity";
    if (!same(l,installed)) return "CR811: installed destructor or projected layout mismatch";
    if (p.releaseOrder.empty() || p.releaseOrder.size() > 128)
        return "CR812: package requires a bounded nonempty ownership tree";
    std::set<std::string> bases;
    for (const auto& a : p.releaseOrder) {
        if (!validName(a.base) || !validName(a.allocator) || !validName(a.size))
            return "CR813: allocation origin or extent is unavailable";
        if (!bases.insert(a.base).second)
            return "CR814: allocation base has multiple owning paths";
    }
    return {};
}

std::string checkDestructor(const Payload& p, const Layout& recovered,
                            const std::vector<Allocation>& releases) {
    if (auto err = checkSeal(p,recovered); !err.empty()) return err;
    if (releases.size() != p.releaseOrder.size())
        return "CR815: destructor must discharge every allocation exactly once";
    for (size_t i = 0; i < releases.size(); ++i) {
        const auto& required = p.releaseOrder[i];
        const auto& actual = releases[i];
        if (actual.base != required.base) return "CR816: wrong allocation base or release order";
        if (actual.allocator != required.allocator) return "CR817: wrong allocator instance";
        if (actual.size != required.size) return "CR818: incompatible allocation extent";
    }
    return {};
}

std::string Registry::admit(const std::string& factory, const Payload& payload,
                            const Layout& installed, const Layout& recovered,
                            const std::vector<Allocation>& releases) {
    if (!validName(factory)) return "CR810: invalid producer identity";
    if (auto err = checkSeal(payload, installed); !err.empty()) return err;
    if (auto err = checkDestructor(payload, recovered, releases); !err.empty()) return err;
    auto [it, inserted] = factories_.emplace(factory,payload.layout);
    if (!inserted && !same(it->second,payload.layout)) return "CR819: conflicting producer layout";
    return {};
}

bool Registry::produces(const std::string& factory, const std::string& interfaceType) const {
    auto found = factories_.find(factory);
    return found != factories_.end() && found->second.interfaceType == interfaceType;
}

Client::Client(std::string interfaceType, unsigned ownerCount, unsigned loanCount)
    : interfaceType_(std::move(interfaceType)) {
    if (!validName(interfaceType_) || ownerCount > 128 || loanCount > 128)
        throw std::invalid_argument("unsupported package client schema");
    owners_.resize(ownerCount);
    loans_.resize(loanCount);
}

bool Client::owns(unsigned owner) const { return owner < owners_.size() && owners_[owner] == Binding::live; }

bool Client::isNull(unsigned owner) const {
    return owner < owners_.size() && owners_[owner] == Binding::null;
}

std::optional<unsigned> Client::origin(unsigned loan) const {
    return loan < loans_.size() ? loans_[loan] : std::nullopt;
}

bool Client::borrowed(unsigned owner) const {
    return std::find(loans_.begin(),loans_.end(),std::optional<unsigned>(owner)) != loans_.end();
}

std::string Client::acquire(const Registry& registry, const std::string& factory, unsigned owner, bool success) {
    if (!registry.produces(factory,interfaceType_)) return "CR820: missing compatible producer proof";
    if (owner >= owners_.size() || owns(owner)) return "CR821: destination must be vacant";
    owners_[owner] = success ? Binding::live : Binding::null;
    return {};
}

std::string Client::move(unsigned from, unsigned to) {
    if (!owns(from) || borrowed(from)) return "CR822: move requires an unborrowed owner";
    if (to >= owners_.size() || owns(to)) return "CR821: destination must be vacant";
    owners_[to] = Binding::live;
    owners_[from] = Binding::empty;
    return {};
}

std::string Client::borrow(unsigned owner, unsigned loan) {
    if (!owns(owner) || loan >= loans_.size() || loans_[loan]) return "CR823: invalid shared loan";
    loans_[loan] = owner;
    return {};
}

std::string Client::end(unsigned loan) {
    if (!origin(loan)) return "CR824: loan is unavailable";
    loans_[loan].reset();
    return {};
}

std::string Client::read(unsigned owner) const {
    return owns(owner) ? "" : "CR825: owner is unavailable";
}

std::string Client::readLoan(unsigned loan) const {
    return origin(loan) ? "" : "CR824: loan is unavailable";
}

std::string Client::consume(unsigned owner) {
    if (!owns(owner) || borrowed(owner)) return "CR826: dispatch requires an unborrowed owner";
    owners_[owner] = Binding::empty;
    return {};
}

bool Client::complete() const {
    return std::none_of(owners_.begin(),owners_.end(),[](Binding binding){ return binding == Binding::live; }) &&
           std::none_of(loans_.begin(),loans_.end(),[](auto loan){ return loan.has_value(); });
}
} // namespace crust::package
