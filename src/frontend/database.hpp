#pragma once
#include <optional>
#include <string>

namespace crust {
std::optional<std::string> validateDatabase(const std::string &directory,
                                            const std::string &source, const std::string &publicHeader);
}
