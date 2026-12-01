#pragma once
#include <istream>
#include <string>

namespace crust::package {
// Validate a group of producer witnesses and all lowered normal client paths.
// Each instruction also supplies its exact expected abstract post-state.
std::string checkLinkedClient(std::istream& input);
}
