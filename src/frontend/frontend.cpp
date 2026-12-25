#include "lowering.hpp"
#include "native_route.hpp"
using namespace crust::frontend;
int main(int argc, char **argv) {
  if (argc > 1 && std::string(argv[1]) == "classify-premises") return classifyPremisesCommand(argc, argv);
  if (argc > 1 && std::string(argv[1]) == "combine") return combineCommand(argc, argv);  // increment D
  if (argc > 1 && (std::string(argv[1]) == "check-components" || std::string(argv[1]) == "check-l1" || std::string(argv[1]) == "verify-l1" || std::string(argv[1]) == "check-l0" || std::string(argv[1]) == "verify" || std::string(argv[1]) == "verify-l0" || std::string(argv[1]) == "compose" ||
                   std::string(argv[1]) == "closure" ||
                   std::string(argv[1]) == "correspond")) {
    // The native configured route has its own options and receipt.
    try {
      return runNativeRoute(argc, argv);
    } catch (...) {
      llvm::outs() << "{\"status\": \"unsupported\", \"failure\": \"internal\"}\n";
      return 2;
    }
  }
  const std::string command = argc > 1 ? argv[1] : "";
  bool database = argc == 5 && std::string(argv[2]) == "-p";
  bool overlay = argc == 5 && std::string(argv[2]) == "--contracts";
  if ((!database && !overlay && argc != 3) ||
      (command != "check" && command != "dump-ir" && command != "coverage" && command != "contracts")) {
    llvm::errs() << "usage: crust {check|dump-ir|coverage|contracts} [-p directory] source.c\n"
                    "       crust verify --function NAME --contracts FILE [-I DIR]... [-D DEF]... [--system DIR]... "
                    "[--target TRIPLE] [--cflag FLAG]... source.c\n"
                    "       crust compose --producer NAME --consumer NAME --contracts FILE [options] source.c\n";
    return 2;
  }
  std::string source = argv[argc - 1];
  // Use the trusted resource beside the running checker, never a path from the
  // analyzed TU. Database validation and AST creation share one byte snapshot.
  static int executableAnchor;
  const auto executable = llvm::sys::fs::getMainExecutable(argv[0], &executableAnchor);
  const auto headerPath = std::filesystem::path(executable).parent_path() / "crust.h";
  std::ifstream bundled(headerPath, std::ios::binary);
  std::string publicHeader(65537, '\0');
  bundled.read(publicHeader.data(), static_cast<std::streamsize>(publicHeader.size()));
  if (bundled.bad() || !bundled.eof() || bundled.gcount() <= 0 || bundled.gcount() > 65536) {
    llvm::errs() << "CR902: missing or unreadable bundled annotation header\n";
    return 2;
  }
  publicHeader.resize(static_cast<std::size_t>(bundled.gcount()));
  if (database) {
    if (auto why = crust::validateDatabase(argv[3], source, publicHeader)) {
      llvm::errs() << "CR903: " << *why << "\n";
      return 2;
    }
  }
  std::ifstream input(source, std::ios::binary);
  if (!input) {
    llvm::errs() << "CR902: cannot open source file\n";
    return 2;
  }
  constexpr std::size_t maxSourceBytes = 1024 * 1024;
  std::string code(maxSourceBytes + 1, '\0');
  input.read(code.data(), static_cast<std::streamsize>(code.size()));
  if (input.bad() ||
      static_cast<std::size_t>(input.gcount()) > maxSourceBytes) {
    llvm::errs() << "CR902: unreadable or oversized source file\n";
    return 2;
  }
  code.resize(static_cast<std::size_t>(input.gcount()));
  std::map<std::string,std::string> headers;
  std::string headerError;
  if (!collectHeaders(std::filesystem::path(source).parent_path(),code,headers,headerError,publicHeader)) {
    llvm::errs() << "CR901: " << headerError << "\n";
    return 2;
  }
  auto fs = llvm::makeIntrusiveRefCnt<llvm::vfs::InMemoryFileSystem>();
  fs->setCurrentWorkingDirectory("/");
  fs->addFile("/crust.h", 0,
              llvm::MemoryBuffer::getMemBufferCopy(publicHeader));
  llvm::json::Object headerDigests;
  for (const auto &[name,content] : headers) {
    fs->addFile("/" + name,0,llvm::MemoryBuffer::getMemBufferCopy(content));
    const auto digest = llvm::SHA256::hash(llvm::arrayRefFromStringRef(content));
    headerDigests[name] = llvm::toHex(digest,true);
  }
  std::vector<std::string> flags{"-xc", "-std=c11", "-pedantic-errors", "-Werror",
                                 "-nostdinc", "-I/", "--no-default-config"};
  if (!overlay) flags.emplace_back("-DCRUST_ANALYSIS=1");
  auto ast = tooling::buildASTFromCodeWithArgs(
      code, flags,
      "/input.c", "clang", std::make_shared<PCHContainerOperations>(),
      tooling::getClangStripDependencyFileAdjuster(), {}, nullptr, fs);
  if (!ast || ast->getDiagnostics().hasErrorOccurred())
    return 2;
  auto &ctx = ast->getASTContext();
  BoundEffects bindings;
  if (overlay && !bindContracts(ctx, argv[3], bindings)) {
    llvm::errs() << "CR904: declaration contract binding failed\n";
    return 2;
  }
  // Legacy guarded preprocessing allows only the bundled annotation switch.
  // Check any written declaration effects before accepting an erased overlay.
  if (overlay && (code.find("crust.h") != std::string::npos || !headers.empty())) {
    flags.emplace_back("-DCRUST_ANALYSIS=1");
    auto annotated = tooling::buildASTFromCodeWithArgs(code, flags, "/input.c", "clang",
        std::make_shared<PCHContainerOperations>(), tooling::getClangStripDependencyFileAdjuster(),
        {}, nullptr, fs);
    if (!annotated || annotated->getDiagnostics().hasErrorOccurred()) return 2;
    for (auto *decl : annotated->getASTContext().getTranslationUnitDecl()->decls()) {
      auto *fn = dyn_cast<FunctionDecl>(decl);
      if (!fn) continue;
      for (const auto &[target,effects] : bindings) {
        if (target->getName() != fn->getName()) continue;
        bool written = fn->hasAttrs();
        for (auto *p : fn->parameters()) written |= p->hasAttrs();
        if (!written) continue;
        if (fn->getNumParams() != target->getNumParams() || annotation(fn) != annotation(target) ||
            returnPermission(fn).has_value() != returnPermission(target).has_value()) return 2;
        for (unsigned i=0; i<fn->getNumParams(); ++i) {
          auto mode = annotation(fn->getParamDecl(i));
          if (fn->hasBody()) {
            if (mode != annotation(target->getParamDecl(i))) return 2;
          } else {
            const bool own = mode == "crust.own" || (mode.empty() && fn->getNumParams()==1);
            if ((!mode.empty() && mode != "crust.own" && mode != "crust.borrow") ||
                own != bool(std::count(effects.consumes.begin(),effects.consumes.end(),i)) ||
                (mode == "crust.borrow") != bool(std::count(effects.shared.begin(),effects.shared.end(),i))) return 2;
          }
        }
        auto first = returnPermission(fn), second = returnPermission(target);
        if (first && (first->shared != second->shared || first->assumed != second->assumed)) return 2;
      }
    }
  }
  ContractScope scope;
  if (!scope.TraverseDecl(ctx.getTranslationUnitDecl())) {
    llvm::errs() << "CR904: function contract requires file-scope function declaration\n";
    return 2;
  }
  llvm::json::Array report;
  std::set<std::string> declarations;
  bool good = true;
  Summaries summaries;
  std::set<const FunctionDecl *> returnDefinitions;
  llvm::json::Object verifiedReturns, borrowedReturns, verifiedBorrowedReturns;
  for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
    auto *f = dyn_cast<FunctionDecl>(decl);
    if (isa<FileScopeAsmDecl>(decl)) {
      llvm::errs() << "CR901: file-scope assembly is unsupported\n";
      return 2;
    }
    if (!f)
      continue;
    for (const auto *a : f->specific_attrs<AnnotateAttr>()) {
      if (a->getAnnotation().starts_with("crust.trust."))
        declarations.insert(trustDescription(f,a->getAnnotation(),ctx));
    }
    const auto mode = returnPermission(f);
    const auto result = borrowedResult(f,ctx);
    if (mode && mode->assumed && result) {
      auto data = resultContract(*result);
      data["assumption"] = "synchronous_nonnull_borrow_no_other_escape";
      borrowedReturns[f->getNameAsString()] = std::move(data);
    }
    bool designated = false;
    for (auto *d : f->redecls())
      for (auto *a : d->specific_attrs<AnnotateAttr>())
        designated |= designatesVerification(a->getAnnotation());
    if (!f->doesThisDeclarationHaveABody() &&
        (!designated || f->hasBody() || f != f->getMostRecentDecl()))
      continue;
    auto &manager = ctx.getSourceManager();
    const auto origin = manager.getExpansionLoc(f->getLocation());
    const std::string declarationFile = manager.isWrittenInMainFile(origin)
        ? source : (std::filesystem::path(source).parent_path() /
                    std::filesystem::path(manager.getFilename(origin).str()).filename()).string();
    llvm::json::Object row{{"function", f->getNameAsString()},
                           {"declaration_file", declarationFile},
                           {"status", "unverified"}};
    if (mode && !mode->assumed) {
      const auto bodyResult = result ? checkReturnedSource({f, f->getParamDecl(result->source), result->shared ? ParameterEffect::ReturnShared : ParameterEffect::ReturnExclusive, Evidence::Definition}, ctx) : ReturnBody::Unsupported;
      if (bodyResult == ReturnBody::Established) {
        auto data = resultContract(*result);
        data["evidence"] = "direct_return_of_bound_parameter";
        data["cfg_scope"] = "instantiated_at_verified_calls";
        row["borrowed_return"] = std::move(data);
        verifiedBorrowedReturns[f->getNameAsString()] = resultContract(*result);
        row["status"] = "verified";
        row["trust"] = llvm::json::Array{};
        returnDefinitions.insert(f);
      } else {
        good = false;
        row["status"] = bodyResult == ReturnBody::WrongSource ? "rejected" : "unsupported";
        row["code"] = bodyResult == ReturnBody::WrongSource ? "CR007" : "CR900";
        row["message"] = "borrowed provider requires a static direct return of its declared source";
        row["line"] = static_cast<int64_t>(manager.getExpansionLineNumber(f->getLocation()));
        row["trust"] = llvm::json::Array{};
      }
    } else if (designated) {
      Lower lower{ctx,summaries,returnDefinitions};
      if (overlay) lower.bound = &bindings;
      const bool exportsInterface = annotation(f) == "crust.return.interface";
      if (exportsInterface) lower.exportingFunction = f;
      bool sig = designatesVerification(annotation(f)) && f->isFirstDecl() &&
                 f->getMostRecentDecl() == f &&
                 (exportsInterface ? handle(f->getReturnType()) : f->getReturnType()->isVoidType()) &&
                 f->getType()->getAs<FunctionProtoType>() && !f->isVariadic();
      for (auto *p : f->parameters())
        sig &= lower.addParameter(f,p);
      if (!f->hasBody())
        lower.fail(f->getLocation(), "designated function has no definition");
      else if (!sig || (exportsInterface && lower.allocators.size() > 1))
        lower.fail(f->getLocation(),
                   "unsupported verified signature or redeclaration");
      else if (lower.body(f)) {
        if (exportsInterface && !lower.exportedField)
          lower.fail(f->getLocation(), "owning interface definition must specify an origin member");
        else lower.error = verify(lower.program);
      }
      llvm::json::Array trust;
      for (auto &t : lower.trust)
        trust.push_back(t);
      row["trust"] = std::move(trust);
      if (!lower.error.code.empty()) {
        good = false;
        row["status"] =
            lower.error.code.rfind("CR9", 0) == 0 ? "unsupported" : "rejected";
        row["code"] = lower.error.code;
        row["message"] = lower.error.message;
        row["line"] = lower.error.line;
      } else {
        if (exportsInterface) {
          row["return_contract"] = lower.interfaceSummary();
          verifiedReturns[f->getNameAsString()] = lower.interfaceSummary();
        }
        if (!lower.incomingOwners.empty() || !lower.sharedFrames.empty())
          row["entry_contract"] = lower.entryContract(f);
        if (!exportsInterface && lower.incomingOwners.empty() && lower.sharedFrames.empty() && f->getStorageClass() == SC_Static && lower.allocators.empty())
          summaries.emplace(f, lower.trust);
        row["status"] =
            lower.trust.empty() ? "verified" : "verified_with_trust";
        if (std::string(argv[1]) == "dump-ir")
          row["ir"] = dump(lower.program);
      }
    }
    report.push_back(std::move(row));
  }
  if (command == "coverage" || command == "contracts") {
    llvm::json::Array contracts;
    for (const auto &declaration : declarations) contracts.push_back(declaration);
    llvm::json::Object inventory{
        {"translation_unit", source}, {"profile", "crust-c11-v2"},
        {"llvm", LLVM_VERSION_STRING}, {"target", ctx.getTargetInfo().getTriple().str()},
        {"annotation_header_sha256",llvm::toHex(llvm::SHA256::hash(llvm::arrayRefFromStringRef(publicHeader)),true)}, {"project_headers", std::move(headerDigests)}, {"database_checked", database}, {"trusted_declarations", std::move(contracts)}};
    inventory["verified_borrowed_returns"] = std::move(verifiedBorrowedReturns);
    inventory["trusted_borrowed_returns"] = std::move(borrowedReturns);
    inventory["verified_interface_returns"] = std::move(verifiedReturns);
    if (command == "coverage") inventory["functions"] = std::move(report);
    llvm::outs() << llvm::formatv("{0:2}\n", llvm::json::Value(std::move(inventory)));
  } else {
    llvm::outs() << llvm::formatv("{0:2}\n", llvm::json::Value(std::move(report)));
  }
  return good ? 0 : 1;
}
