struct ExtraOperands {
  // Decode only value-preserving wrappers that the ownership frontend admits.
  // A reference to an arbitrary local does not imply enclosing recovery.
  const Expr *value(const Expr *expr) const {
    while (true) {
      expr = expr->IgnoreParens();
      const auto *cast = dyn_cast<ImplicitCastExpr>(expr);
      if (!cast) return expr;
      switch (cast->getCastKind()) {
      case CK_LValueToRValue: case CK_NoOp: case CK_FunctionToPointerDecay:
        break;
      case CK_BitCast:
        if (!cast->getType()->isVoidPointerType() ||
            !cast->getSubExpr()->getType()->isPointerType()) return expr;
        break;
      default: return expr;
      }
      expr = cast->getSubExpr();
    }
  }

  llvm::json::Object operand(const Expr *expr) const {
    expr = value(expr);
    if (const auto *size = dyn_cast<UnaryExprOrTypeTraitExpr>(expr)) {
      if (size->getKind() == UETT_SizeOf && size->isArgumentType())
        return llvm::json::Object{{"kind","sizeof"},{"type",size->getArgumentType().getAsString()}};
    }
    const auto *field = dyn_cast<MemberExpr>(expr);
    if (field && field->isArrow()) expr = value(field->getBase());
    const auto *ref = dyn_cast<DeclRefExpr>(expr);
    const auto *local = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
    if (!local || !local->isLocalVarDecl() || !local->hasInit()) return llvm::json::Object{{"kind","other"}};
    const auto *recovery = dyn_cast<CStyleCastExpr>(value(local->getInit()));
    if (!recovery || recovery->getCastKind() != CK_BitCast) return llvm::json::Object{{"kind","other"}};
    const auto *src = dyn_cast<DeclRefExpr>(value(recovery->getSubExpr()));
    const auto *param = src ? dyn_cast<ParmVarDecl>(src->getDecl()) : nullptr;
    if (!param || param->getFunctionScopeIndex() != 0 || param->getDeclContext() != local->getDeclContext())
      return llvm::json::Object{{"kind","other"}};
    if (field) return llvm::json::Object{{"kind","field"},{"name",field->getMemberDecl()->getNameAsString()}};
    return llvm::json::Object{{"kind","parent"}};
  }

  bool observe(CallExpr *call, ASTContext &ctx) {
    const auto *target = call->getDirectCallee();
    if (!target || call->getNumArgs() != 3) return true;
    auto &sm = ctx.getSourceManager();
    auto loc = sm.getExpansionLoc(call->getBeginLoc());
    if (!loc.isFileID()) return false;
    llvm::json::Array args;
    for (const auto *arg : call->arguments()) args.push_back(operand(arg));
    callOperands.push_back(llvm::json::Object{{"offset",sm.getFileOffset(loc)},
        {"id","0x" + llvm::utohexstr(reinterpret_cast<uintptr_t>(call),true)},
        {"target",target->getNameAsString()},{"args",std::move(args)}});
    return true;
  }
  llvm::json::Array callOperands;
  llvm::json::Object windowOps;
  static std::string windowArg(const Expr *e) {
    e = e->IgnoreParenImpCasts();
    if (const auto *m = dyn_cast<MemberExpr>(e)) {
      if (!m->isArrow()) return {};
      const auto *r = dyn_cast<DeclRefExpr>(m->getBase()->IgnoreParenImpCasts());
      if (!r || !isa<ParmVarDecl>(r->getDecl())) return {};
      return m->getMemberDecl()->getNameAsString();
    }
    if (const auto *v = dyn_cast<IntegerLiteral>(e))
      if (v->getValue().isZero()) return "0";
    return {};
  }
  void observe(const BinaryOperator *binary) {
    auto left = windowArg(binary->getLHS());
    auto right = windowArg(binary->getRHS());
    if (!left.empty() && !right.empty())
      windowOps["0x" + llvm::utohexstr(reinterpret_cast<uintptr_t>(binary),true)] =
          llvm::json::Array{binary->getOpcodeStr(), left, right};
  }
};
