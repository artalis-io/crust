#pragma once
#include <string>
#include <map>
namespace clang { class ASTContext; }
namespace crust::l1 {
std::string lower(clang::ASTContext &, const std::string &name, const std::string &contract);
struct Spec {
  std::string name,record,allocator,resize,descriptor,child,length,capacity,unit;
  std::map<std::string,std::string> headers;
};
bool parse(const std::string &, Spec &);
bool corresponds(clang::ASTContext &, const std::string &name, const std::string &wire, const Spec &);
bool check(const std::string &wire);
}
