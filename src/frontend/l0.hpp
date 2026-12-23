#pragma once
#include <string>
namespace clang { class ASTContext; }
namespace crust::l0 {
std::string lower(clang::ASTContext &, const std::string &name, const std::string &contract);
bool corresponds(clang::ASTContext &, const std::string &name, const std::string &wire);
bool check(const std::string &wire);
}
