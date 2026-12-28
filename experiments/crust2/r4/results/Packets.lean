import Coverage
import Cases
namespace Crust2.Flow
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
def rows7 : List Row := [
  ⟨⟨0,"FunctionDecl","","",[1, 2],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21594",""⟩,["origin", "typed-operands", "evaluation-context", "domain", "parameter-binding", "nonvacuity"]⟩,
  ⟨⟨1,"ParmVarDecl","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21629",""⟩,["origin", "typed-operands", "evaluation-context", "adjusted-type"]⟩,
  ⟨⟨2,"CompoundStmt","","",[3, 8, 14],[3],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "successors", "sequencing"]⟩,
  ⟨⟨3,"DeclStmt","","",[4],[8],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "successors", "sequencing"]⟩,
  ⟨⟨4,"VarDecl","","",[5],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21663",""⟩,["origin", "typed-operands", "evaluation-context", "local-lifetime", "initializer"]⟩,
  ⟨⟨5,"CStyleCastExpr","","",[6],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "conversion", "provenance"]⟩,
  ⟨⟨6,"ImplicitCastExpr","","read",[7],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨7,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21629",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩,
  ⟨⟨8,"DeclStmt","","",[9],[14],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "successors", "sequencing"]⟩,
  ⟨⟨9,"VarDecl","","",[10],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21714",""⟩,["origin", "typed-operands", "evaluation-context", "local-lifetime", "initializer"]⟩,
  ⟨⟨10,"ImplicitCastExpr","","read",[11],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨11,"MemberExpr","","project",[12],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:858",""⟩,["origin", "typed-operands", "evaluation-context", "designation", "live", "layout", "footprint"]⟩,
  ⟨⟨12,"ImplicitCastExpr","","read",[13],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨13,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21663",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩,
  ⟨⟨14,"CallExpr","","release",[15, 17, 19, 22],[-1],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "successors", "instance", "base", "current-owner", "exact-size", "no-loan", "retirement", "null-arm"]⟩,
  ⟨⟨15,"ImplicitCastExpr","","",[16],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "conversion", "provenance"]⟩,
  ⟨⟨16,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/include/keel/allocator.h:9591",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩,
  ⟨⟨17,"ImplicitCastExpr","","read",[18],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨18,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21714",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩,
  ⟨⟨19,"ImplicitCastExpr","","",[20],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "conversion", "provenance"]⟩,
  ⟨⟨20,"ImplicitCastExpr","","read",[21],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨21,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21663",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩,
  ⟨⟨22,"UnaryExprOrTypeTraitExpr","","sizeof",[23],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "static-size", "unevaluated"]⟩,
  ⟨⟨23,"ParenExpr","","",[24],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "sequencing"]⟩,
  ⟨⟨24,"UnaryOperator","*","designate",[25],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "designation", "bounds", "lifetime"]⟩,
  ⟨⟨25,"ImplicitCastExpr","","read",[26],[],"other","",""⟩,["origin", "typed-operands", "evaluation-context", "live", "permission", "initialized", "read-type", "noninterference"]⟩,
  ⟨⟨26,"DeclRefExpr","","",[],[],"other","/private/tmp/growth.2PZi2k/replay-keel/integrations/codec/miniz/decompress_miniz.c:21663",""⟩,["origin", "typed-operands", "evaluation-context", "declaration"]⟩]
theorem inventory7 : exactRows rows7 p7 [23, 24, 25, 26] = true := by decide +kernel
theorem accepted7_0 : discharge rows7 p7 [23, 24, 25, 26] s7_0 q7_0 = true := attached inventory7 check7_0
