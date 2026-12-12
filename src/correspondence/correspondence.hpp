// Independent native source correspondence (N3).
//
// Checks that a lowered configured graph is the graph of its source: the same
// events on every path, a single typed source-to-graph binding, and the
// declarations, layouts and contract premises they rely on. It is a port of the
// qualified Python checkers (src/contracts/allocator_correspondence.py,
// record_members.py, entry_premises.py, composition_correspondence.py) and is
// differentially qualified against them.
//
// Independence: this library is given its own, separately parsed ASTContext
// (the same snapshot bytes and compiler configuration as lowering), reads it
// through Clang's JSON AST serialization exactly as the Python checker does, and
// takes layout facts from that ASTContext. It never includes the lowering, the
// audit consumer or the kernel (enforced at build time), and never reads their
// receipts or derived mappings. The graph text is read by its own reader.
#pragma once
#include "llvm/Support/JSON.h"
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class Preprocessor;
}

namespace crust::correspondence {

// A refusal: `structural` when the input does not have the shape the checker
// reads (the Python checker's KeyError/ValueError/IndexError), otherwise the
// obligation's message, verbatim.
struct Refusal {
  std::string message;
  bool structural = false;
};

struct Outcome {
  std::optional<llvm::json::Value> result;  // the correspondence evidence object
  std::optional<Refusal> refusal;
};

class Session {
public:
  // `source` is the analysed file's exact snapshot bytes.
  // With `pp`, the session also keeps the unit's macro table (for alignment bindings).
  Session(clang::ASTContext &ctx, std::string source, const clang::Preprocessor *pp = nullptr);
  ~Session();
  // Allocator-instance providers, exported-record constructions and
  // consumed-record providers. `contracts` are the normalized rows. With a
  // non-null `trace`, the per-obligation record of the decision procedure.
  // `binding`: derived-alignment bindings to check against this unit (its configuration
  // header's identity, the constant from its own macro table, the declared alignment).
  Outcome check(const std::string &function, const std::string &graph, const llvm::json::Array &contracts,
                const std::string &sourceSha, llvm::json::Object *trace = nullptr,
                const llvm::json::Array *binding = nullptr);
  // The consumed-record provider's E1-E7 premises (check.py with
  // entry_premises.validate): the formal is read from this session's AST.
  struct Premises premises(const std::string &function, const std::vector<std::string> &trust,
                           const llvm::json::Object &entry, int64_t recordBytes);
  // Container layout as `record_members.container_layout` computes it (for the
  // composition binding): row, member kinds and the modeled field ids.
  struct Impl;

private:
  std::unique_ptr<Impl> impl;
  friend Outcome compositionBinding(Session &, const llvm::json::Object &, const std::string &, const llvm::json::Object &,
                                    const std::string &, const llvm::json::Array &);
  friend Outcome closureBinding(Session &, const llvm::json::Object &, const std::string &, const llvm::json::Object &,
                                const std::string &, const llvm::json::Array &);
};

// The E1-E7 entry premises (`entry_premises.validate`): lowering's premise keys
// must be exactly the contract's; returns the receipt's premise lines.
struct Premises {
  std::vector<std::string> lines;
  std::optional<std::string> refusal;
};
Premises entryPremises(const std::vector<std::string> &trust, const std::string &function, const std::string &formal,
                       const llvm::json::Object &entry, int64_t recordBytes);
// M4: the declared exit obligations' guarantee lines (entry_premises.exit_ensures).
std::vector<std::string> exitEnsures(const llvm::json::Object &entry);

// The composition source binding (`composition_correspondence.check`) of a
// producer and a consumer in one configured translation unit (one Session).
Outcome compositionBinding(Session &session, const llvm::json::Object &producerRow, const std::string &producerGraph,
                           const llvm::json::Object &consumerRow, const std::string &consumerGraph,
                           const llvm::json::Array &contracts);
// L1: the contract-closure source binding (`closure_correspondence.check`): a factory or borrowed-record
// producer against a borrowed-record or consumed-record consumer, with the consumer's premised scalars.
Outcome closureBinding(Session &session, const llvm::json::Object &producerRow, const std::string &producerGraph,
                       const llvm::json::Object &consumerRow, const std::string &consumerGraph,
                       const llvm::json::Array &contracts);

}  // namespace crust::correspondence
