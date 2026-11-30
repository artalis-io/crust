#pragma once

#include <map>
#include <optional>
#include <string>
#include <vector>

namespace crust::package {

// Names are scope-qualified value identities assigned by lowering. size is the
// captured symbolic byte extent, including the version of any mutable operand.
struct Allocation { std::string base, allocator, size; };
struct Layout { std::string interfaceType, concreteType, member, destructor; };
struct Payload {
    Layout layout;
    std::vector<Allocation> releaseOrder; // children before parent, root last
};

std::string checkSeal(const Payload& payload, const Layout& installed);
std::string checkDestructor(const Payload& payload, const Layout& recovered,
                            const std::vector<Allocation>& releases);

// An interface contract is available to consumers only after registration of
// both the factory and destructor evidence for each admitted success case.
class Registry {
public:
    std::string admit(const std::string& factory, const Payload& payload,
                      const Layout& installed, const Layout& recovered,
                      const std::vector<Allocation>& releases);
    bool produces(const std::string& factory, const std::string& interfaceType) const;
private:
    std::map<std::string, Layout> factories_;
};

// One client analysis can be instantiated with any registered producer for the
// same interface. Owner and loan places are separate and function-local.
class Client {
public:
    Client(std::string interfaceType, unsigned ownerCount, unsigned loanCount);
    std::string acquire(const Registry& registry, const std::string& factory, unsigned owner,
                        bool success = true);
    std::string move(unsigned from, unsigned to);
    std::string borrow(unsigned from, unsigned loan);
    std::string end(unsigned loan);
    std::string read(unsigned owner) const;
    std::string readLoan(unsigned loan) const;
    std::string consume(unsigned owner);
    bool complete() const;
    bool canMutate(unsigned owner) const { return owns(owner) && !borrowed(owner); }
    bool owns(unsigned owner) const;
    bool isNull(unsigned owner) const;
    std::optional<unsigned> origin(unsigned loan) const;
private:
    bool borrowed(unsigned owner) const;
    std::string interfaceType_;
    enum class Binding { empty, null, live };
    std::vector<Binding> owners_;
    std::vector<std::optional<unsigned>> loans_;
};

} // namespace crust::package
