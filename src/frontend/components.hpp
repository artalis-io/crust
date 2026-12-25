#pragma once
#include <string>
namespace clang { class ASTContext; }
namespace crust::components {
struct Contract {
  std::string function, record, mode, member, type;
  unsigned fallback = 0;
  bool reads() const { return type != "void"; }
};
std::string lower(clang::ASTContext &, const Contract &);
bool corresponds(clang::ASTContext &, const Contract &, const std::string &);
}
