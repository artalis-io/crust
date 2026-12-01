#pragma once
#include "kernel.hpp"
#include <iosfwd>

namespace crust {
bool scalarDeclaration(Program &, const std::vector<std::string> &);
bool validScalarBranch(const ScalarGraph &, const ScalarBranch &);
Result checkScalarBindings(const Program &);
void writeScalarDeclarations(std::ostream &, const ScalarGraph &);
} // namespace crust
