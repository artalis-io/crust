#pragma once
#include <string>
#include <map>
namespace clang { class ASTContext; }
namespace crust::components {
struct Contract {
  std::string function, record, mode, member, type;
  unsigned fallback = 0;
  std::string config, descriptor, length, capacity, child, query, configRecord;
  std::string resize, allocator;
  std::map<std::string,std::string> headers;
  bool grows() const { return !query.empty(); }
  bool reads() const { return type != "void"; }
};
std::string lowerGrowth(clang::ASTContext &, const Contract &);
bool matchGrowth(clang::ASTContext &, const Contract &, const std::string &);
std::string lower(clang::ASTContext &, const Contract &);
bool corresponds(clang::ASTContext &, const Contract &, const std::string &);
}
