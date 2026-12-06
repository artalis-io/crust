#include "audit_consumer.hpp"
namespace {
using namespace clang;

class Action : public PluginASTAction {
  bool ParseArgs(const CompilerInstance &, const std::vector<std::string> &args) override {
    if (args.size() < 2) return false;
    path=args.front();
    selected.insert(args.begin()+1,args.end());
    return true;
  }
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &ci, llvm::StringRef) override {
    return std::make_unique<Audit>(path,selected,ci);
  }
  std::string path;
  std::set<std::string> selected;
};
#ifndef CRUST_AUDIT_ACTION
#define CRUST_AUDIT_ACTION "crust-admission-audit"
#endif
FrontendPluginRegistry::Add<Action> registration(CRUST_AUDIT_ACTION,"audit C declarators and AST events");
}
