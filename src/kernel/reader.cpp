#include "reader.hpp"
#include "scalar_cfg.hpp"
#include <algorithm>
#include <cctype>
#include <charconv>
#include <istream>
#include <iterator>
#include <sstream>
#include <string_view>

namespace crust {
namespace {
// M1.1: the canonical input language, Lean `inputContract` exactly: at most 1 MiB in all; printable ASCII
// (0x20-0x7E) and line feeds only; one optional final line feed; every line non-blank, at most 4096 bytes,
// indentation (spaces) then tokens separated by single spaces, no trailing space.
bool canonicalInput(const std::string &text) {
  if (text.size() > 1048576) return false;
  const std::string body = !text.empty() && text.back() == '\n' ? text.substr(0, text.size() - 1) : text;
  size_t start = 0;
  while (true) {
    const size_t end = body.find('\n', start);
    const std::string line = body.substr(start, end == std::string::npos ? std::string::npos : end - start);
    if (line.size() > 4096) return false;
    for (const char c : line)
      if (static_cast<unsigned char>(c) < 0x20 || static_cast<unsigned char>(c) > 0x7e) return false;
    const size_t first = line.find_first_not_of(' ');
    if (first == std::string::npos) return false;                       // blank
    if (line.back() == ' ' || line.find("  ", first) != std::string::npos) return false;  // spacing
    if (end == std::string::npos) return true;
    start = end + 1;
  }
}
// M1.1: an embedded-graph header or its end, as Lean splitEmbedded matches them (the exact words of an unindented
// line): `provider N`, `provider N direct`, `end_provider`.
std::vector<std::string> spaceWords(const std::string &line) {
  std::vector<std::string> out;
  size_t start = 0;
  while (true) {
    const size_t end = line.find(' ', start);
    out.push_back(line.substr(start, end == std::string::npos ? std::string::npos : end - start));
    if (end == std::string::npos) return out;
    start = end + 1;
  }
}
bool headerLine(const std::string &line) {
  const auto w = spaceWords(line);
  return (w.size() == 2 && w[0] == "provider") || (w.size() == 3 && w[0] == "provider" && w[2] == "direct");
}
template<typename UInt>
bool number(std::string_view word, UInt &value) {
  if (word.empty())
    return false;
  auto end = word.data() + word.size();
  auto result = std::from_chars(word.data(), end, value);
  return result.ec == std::errc{} && result.ptr == end;
}
bool projection(const std::vector<std::string>& words, size_t start, IntProjection& f) {
  return number(words[start], f.record) && number(words[start+1], f.member) &&
         ((f.type = words[start+2]) == "int" || f.type == "uint" || f.type == "long" || f.type == "ulong" || f.type == "llong" || f.type == "ullong") && number(words[start+3], f.bits) &&
         (f.bits == 16 || f.bits == 32 || f.bits == 64) && number(words[start+4], f.bitOffset);
}
// M1: nested embedded graphs. The caller read by the outermost parse is at depth 0; a graph embedded in a
// depth-k graph is at depth k+1 (at most 3); every embedded graph occurrence of the whole structure is counted
// (at most 16), as Lean decodeCallerNested counts them.
thread_local unsigned embeddingDepth = 0;
thread_local unsigned embeddedOccurrences = 0;
} // namespace
Result parse(std::istream &input, Program &output) {
  // M1.1: the whole input is read and checked against the canonical input language before anything is parsed (an
  // embedded graph's text is part of an input already checked).
  std::istringstream stream;
  {
    std::string all;
    for (int c; (c = input.get()) != std::istream::traits_type::eof();) {
      if (all.size() > 1048576) break;
      all.push_back(static_cast<char>(c));
    }
    if (embeddingDepth == 0 && !canonicalInput(all))
      return Result{"CR900", "input outside the canonical input language (1 MiB, printable ASCII, canonical lines)", 0};
    stream.str(all);
  }
  if (embeddingDepth == 0) embeddedOccurrences = 0;
  Program parsed;
  bool header = false;
  bool terminated = true;
  unsigned line = 0;
  size_t bytes = 0;
  auto bad = [&] {
    return Result{"CR900", "malformed or oversized textual IR", line};
  };
  while (stream.peek() != std::istream::traits_type::eof()) {
    std::string row;
    ++line;
    for (int c;
         (c = stream.get()) != std::istream::traits_type::eof() && c != '\n';) {
      if (row.size() == 4096 || ++bytes > 1048576)
        return bad();
      row.push_back(static_cast<char>(c));
    }
    std::istringstream fields(row);
    std::vector<std::string> w;
    for (std::string word; fields >> word;)
      w.push_back(word);
    if (w.empty())
      return bad();
    if (!header) {
      if (w != std::vector<std::string>{"crust-ir", "1"})
        return bad();
      header = true;
      continue;
    }
    unsigned index = 0;
    if (w[0] == "provider" || w[0] == "end_provider") {
      // M1.1: a header is an unindented line of exactly these words (Lean splitEmbedded); any other line that
      // starts with these words is no directive of the graph language.
      if (w[0] == "end_provider" || !headerLine(row)) return bad();
      // provider ID … end_provider (L3b): an embedded provider graph, summarized from its verified returns.
      // M1: `provider ID direct` marks a direct-call target (resolved by `call`, not by an interface slot).
      unsigned id;
      const bool direct = w.size() == 3 && w[2] == "direct";
      if ((w.size() != 2 && !direct) || !number(w[1], id) || !parsed.blocks.empty() || parsed.dispatchTargets.count(id) ||
          parsed.nullableTargets.count(id))
        return bad();
      if (embeddingDepth + 1 > 3 || ++embeddedOccurrences > 16)
        return Result{"CR902", "embedded provider refused (dependency limit: depth 3, 16 embedded graphs)", line};
      std::string text;
      bool closed = false;
      unsigned nested = 0;  // M1: an embedded graph's own embedded blocks stay inside its text
      while (stream.peek() != std::istream::traits_type::eof()) {
        std::string inner;
        ++line;
        for (int c; (c = stream.get()) != std::istream::traits_type::eof() && c != '\n';) {
          if (inner.size() == 4096 || ++bytes > 1048576) return bad();
          inner.push_back(static_cast<char>(c));
        }
        if (inner == "end_provider") {
          if (nested == 0) { closed = true; break; }
          --nested;
        } else if (headerLine(inner)) {
          ++nested;
        }
        text += inner + "\n";
      }
      if (!closed) return bad();
      Program provider;
      std::istringstream in(text);
      ++embeddingDepth;
      const Result inner = parse(in, provider);
      --embeddingDepth;
      if (inner.code == "CR902") return inner;  // a nested dependency's limit or refusal, as such
      if (!inner.code.empty()) return bad();
      // L3d: a dispatch target's receiver is premised live (Lean decodeCallerAt). M1.2: a provider whose root is
      // nullable is admitted only as a direct target, summarized by nullableSummaryOf into nullableTargets.
      if (provider.entryRootNullable) {
        const auto nullable = direct ? nullableSummaryOf(provider) : std::nullopt;
        if (!nullable) return Result{"CR902", "embedded provider refused (not verified, or outside the summary model)", line};
        parsed.nullableTargets.emplace(id, *nullable);
      } else {
        const auto summary = summaryOf(provider);
        if (!summary) return Result{"CR902", "embedded provider refused (not verified, or outside the summary model)", line};
        parsed.dispatchTargets.emplace(id, *summary);
      }
      if (direct) parsed.directTargets.insert(id);
      parsed.providerGraphs.emplace_back(id, text);
      continue;
    }
    // M1: `call RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO` is the dispatch form without the slot.
    const bool nullableCall = w[0] == "call_nullable";  // M1.2
    if (nullableCall) w[0] = "call";
    const bool directCall = w[0] == "call";
    if (directCall) {
      if (w.size() != 10) return bad();
      w.insert(w.begin() + 1, "0");
      w[0] = "dispatch";
    }
    if (w[0] == "dispatch") {
      // dispatch SLOT RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO (L3b)
      if (parsed.blocks.empty() || terminated || w.size() != 11 || w[8].front() != '@') return bad();
      auto& block = parsed.blocks.back();
      DispatchCall d;
      d.direct = directCall;
      d.nullable = nullableCall;
      auto list = [&](const std::string& word, std::vector<unsigned>& out) {
        if (word == "-") return true;
        std::istringstream items(word);
        for (std::string item; std::getline(items, item, ',');) {
          unsigned v;
          if (!number(item, v)) return false;
          out.push_back(v);
        }
        return true;
      };
      auto typed = [&](const std::string& word) {
        if (word == "-") return true;
        std::istringstream items(word);
        for (std::string item; std::getline(items, item, ',');) {
          unsigned v;
          if (item.size() < 3 || item[1] != ':' || (item[0] != 's' && item[0] != 'v') || !number(item.substr(2), v))
            return false;
          d.args.push_back(v);
          d.argKinds.push_back(item[0]);
        }
        return true;
      };
      unsigned yes, no;
      if (!number(w[1], d.slot) || !number(w[2], d.recv) || !number(w[3], d.provider) || !typed(w[4]) ||
          !list(w[5], d.current) || !list(w[6], d.fresh) || !number(std::string_view(w[8]).substr(1), block.line) ||
          !number(w[9], yes) || !number(w[10], no)) return bad();
      if (w[7] != "none") {
        const auto colon = w[7].find(':');
        if (colon == std::string::npos) return bad();
        const std::string op = w[7].substr(0, colon), value = w[7].substr(colon + 1);
        if (op != "gt" && op != "ge" && op != "lt" && op != "le" && op != "eq" && op != "ne") return bad();
        std::int64_t k;
        const auto r = std::from_chars(value.data(), value.data() + value.size(), k);
        if (r.ec != std::errc{} || r.ptr != value.data() + value.size()) return bad();
        d.test = std::make_pair(op, k);
      }
      if (d.recv >= parsed.slots.size() || parsed.slots[d.recv].kind != Kind::Owner) return bad();
      for (unsigned k : d.current) if (k >= parsed.slots.size() || parsed.slots[k].kind != Kind::Symbol) return bad();
      for (unsigned k : d.fresh) if (k >= parsed.slots.size() || parsed.slots[k].kind != Kind::Symbol) return bad();
      block.guard = Guard::Dispatch;
      block.slot = d.recv;
      block.successors = {yes, no};
      block.dispatch = std::move(d);
      terminated = true;
      continue;
    }
    if (w[0] == "scalar_function") {
      if (w.size() != 3 || (w[1] != "int" && w[1] != "void" && w[1] != "pointer") || parsed.sharedInput ||
          parsed.scalarSignatureBits || !parsed.slots.empty() || !parsed.blocks.empty() ||
          !number(w[2],parsed.scalarSignatureBits) || !parsed.scalarSignatureBits) return bad();
      parsed.voidResult = w[1] == "void";
      parsed.pointerResult = w[1] == "pointer";
    } else if (w[0] == "exit_record") {
      // exit_record ROOT INSTANCE KEY ALIGNMENT: the premised state of a successful export.
      ExitRecord e{};
      if (parsed.exitRecord || !parsed.aggregate || parsed.aggregate->mode != PackageMode::Construct ||
          !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 5 || !number(w[1],e.root) ||
          !number(w[2],e.instance) || !number(w[3],e.key) || !number(w[4],e.alignment) || !e.alignment) return bad();
      parsed.exitRecord = e;
    } else if (w[0] == "exit_descriptor" || w[0] == "exit_child") {
      // exit_descriptor MEMBER STORAGE; exit_child CHILD EXTENT_MEMBER
      unsigned x, y;
      if (!parsed.exitRecord || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1],x) || !number(w[2],y)) return bad();
      auto& target = w[0] == "exit_descriptor" ? parsed.exitRecord->descriptor : parsed.exitRecord->child;
      if (target) return bad();
      target = std::make_pair(x,y);
    } else if (w[0] == "token") {
      // token SLOT BITS: an immutable scalar produced by one input conversion.
      unsigned slot, bits;
      if (!parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 || !number(w[1],slot) ||
          !number(w[2],bits) || (bits != 32 && bits != 64) || !parsed.tokens.emplace(slot,bits).second) return bad();
    } else if (w[0] == "designator") {
      // designator ID NAME: the static function whose address a function store writes.
      std::uint64_t id;
      if (!parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 || !number(w[1],id) || w[2].empty() ||
          !(std::isalpha(static_cast<unsigned char>(w[2][0])) || w[2][0] == '_') ||
          !std::all_of(w[2].begin(),w[2].end(),[](char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_'; }) ||
          std::any_of(parsed.designators.begin(),parsed.designators.end(),[&](const auto& d) { return d.second == w[2]; }) ||
          !parsed.designators.emplace(id,w[2]).second) return bad();
    } else if (w[0] == "owned_extent") {
      // owned_extent CHILD REC MEMBER: the extent member of an owned field.
      unsigned child, record, member;
      if (!parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 || !number(w[1],child) ||
          !number(w[2],record) || !number(w[3],member) ||
          !parsed.ownedExtents.emplace(child,std::make_pair(record,member)).second) return bad();
    } else if (w[0] == "entry_record") {
      // entry_record ROOT INSTANCE KEY ALIGNMENT
      EntryRecord e{};
      if (parsed.entryRecord || !parsed.aggregate || parsed.aggregate->mode != PackageMode::Consume ||
          !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 5 || !number(w[1],e.root) ||
          !number(w[2],e.instance) || !number(w[3],e.key) || !number(w[4],e.alignment) || !e.alignment) return bad();
      parsed.entryRecord = e;
    } else if (w[0] == "entry_descriptor") {
      // entry_descriptor MEMBER STORAGE
      unsigned member, storage;
      if (!parsed.entryRecord || parsed.entryRecord->descriptor || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 3 || !number(w[1],member) || !number(w[2],storage)) return bad();
      parsed.entryRecord->descriptor = std::make_pair(member,storage);
    } else if (w[0] == "entry_child") {
      // entry_child CHILD CAP_MEMBER live|nullable
      EntryChild c{};
      if (!parsed.entryRecord || parsed.entryRecord->child || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 4 || !number(w[1],c.slot) || !number(w[2],c.cap) || (w[3] != "live" && w[3] != "nullable")) return bad();
      c.nullable = w[3] == "nullable";
      parsed.entryRecord->child = c;
    } else if (w[0] == "receiver") {
      // receiver shared|exclusive (a borrowed-receiver provider)
      if (!parsed.borrowShape || parsed.receiver || !parsed.entryRecord || !parsed.slots.empty() ||
          !parsed.blocks.empty() || w.size() != 2 || (w[1] != "shared" && w[1] != "exclusive")) return bad();
      parsed.receiver = w[1] == "shared" ? ReceiverMode::Shared : ReceiverMode::Exclusive;
    } else if (w[0] == "entry_root_nullable") {
      // entry_root_nullable (L3d): the borrowed caller's root may be null (a separate alternative)
      if (!parsed.receiver || parsed.entryRootNullable || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 1)
        return bad();
      parsed.entryRootNullable = true;
    } else if (w[0] == "entry_scalar") {
      // entry_scalar MEMBER SYMBOL: the member's entry value is the symbol (M2b)
      EntryScalar e{};
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1],e.member) || !number(w[2],e.symbol)) return bad();
      for (const auto& other : parsed.entryRecord->scalars)
        if (other.member == e.member || other.symbol == e.symbol) return bad();
      parsed.entryRecord->scalars.push_back(e);
    } else if (w[0] == "entry_relation") {
      // entry_relation le A B | entry_relation le_if_positive X A B (members)
      EntryRelation r{};
      unsigned x;
      const bool conditional = w.size() == 5 && w[1] == "le_if_positive";
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() ||
          !((w.size() == 4 && w[1] == "le") || conditional) ||
          (conditional && !number(w[2],x)) || !number(w[w.size()-2],r.a) || !number(w[w.size()-1],r.b)) return bad();
      if (conditional) r.ifPositive = x;
      parsed.entryRecord->relations.push_back(r);
    } else if (w[0] == "exit_relation") {
      // exit_relation le A B | exit_relation le_if_positive X A B (members; M4)
      EntryRelation r{};
      unsigned x;
      const bool conditional = w.size() == 5 && w[1] == "le_if_positive";
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() ||
          !((w.size() == 4 && w[1] == "le") || conditional) ||
          (conditional && !number(w[2],x)) || !number(w[w.size()-2],r.a) || !number(w[w.size()-1],r.b)) return bad();
      if (conditional) r.ifPositive = x;
      parsed.entryRecord->exitRelations.push_back(r);
    } else if (w[0] == "entry_initialized") {
      // entry_initialized MEMBER (M4): the child's first MEMBER bytes are initialized, at entry and exit
      unsigned m;
      if (!parsed.entryRecord || !parsed.entryRecord->child || parsed.entryRecord->initialized ||
          !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 2 || !number(w[1],m)) return bad();
      parsed.entryRecord->initialized = m;
    } else if (w[0] == "resize_preserves_prefix") {
      // resize_preserves_prefix (M4, R5)
      if (!parsed.entryRecord || parsed.entryRecord->prefixPreserved || !parsed.slots.empty() ||
          !parsed.blocks.empty() || w.size() != 1) return bad();
      parsed.entryRecord->prefixPreserved = true;
    } else if (w[0] == "interface_table") {
      // interface_table OFFSET SIZE (L3a): the record's function-pointer table, in bytes
      unsigned o, n;
      if (!parsed.integerRecord || parsed.interfaceTable || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 3 || !number(w[1],o) || !number(w[2],n) || n == 0 ||
          static_cast<std::uint64_t>(o) + n > parsed.integerRecord->bytes) return bad();
      parsed.interfaceTable = std::make_pair(o, n);
    } else if (w[0] == "entry_interface") {
      // entry_interface OFFSET:DESIGNATOR... (L3a): the receiver's premised interface, tiling the table
      if (!parsed.interfaceTable || !parsed.entryRecord || parsed.entryInterface || !parsed.slots.empty() ||
          !parsed.blocks.empty() || w.size() < 2 || w.size() > 65) return bad();
      std::vector<std::pair<unsigned,unsigned>> slots;
      for (size_t k = 1; k < w.size(); ++k) {
        const auto colon = w[k].find(':');
        unsigned o, d;
        if (colon == std::string::npos || w[k].find(':', colon + 1) != std::string::npos ||
            !number(w[k].substr(0, colon), o) || !number(w[k].substr(colon + 1), d)) return bad();
        slots.emplace_back(o, d);
      }
      const unsigned width = parsed.integerRecord->pointerBits / 8;
      const auto [to, tn] = *parsed.interfaceTable;
      if (width == 0 || static_cast<std::uint64_t>(slots.size()) * width != tn) return bad();
      for (size_t k = 0; k < slots.size(); ++k)
        if (slots[k].first != to + k * width) return bad();
      parsed.entryInterface = std::move(slots);
    } else if (w[0] == "source_region" || w[0] == "source_disjoint" || w[0] == "source_unshared") {
      // source_region SRC LEN | source_disjoint SRC | source_unshared SRC (M5; provider ordinals)
      unsigned src, len = 0;
      const bool region = w[0] == "source_region";
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != (region ? 3u : 2u) ||
          !number(w[1],src) || (region && !number(w[2],len))) return bad();
      const auto declared = [&](unsigned o, const char* kind) {
        return std::find(parsed.providerInputs.begin(), parsed.providerInputs.end(),
                         std::make_pair(o, std::string(kind))) != parsed.providerInputs.end(); };
      if (!declared(src, "byte_source") || (region && !declared(len, "size"))) return bad();
      if (region ? !parsed.sourceRegions.emplace(src, len).second
                 : !(w[0] == "source_disjoint" ? parsed.sourceDisjoint : parsed.sourceUnshared).insert(src).second)
        return bad();
    } else if (w[0] == "copy_bytes") {
      // copy_bytes CHILD OFF N END SRC @L (M5)
      Instruction i{Op::CopyBytes, 0};
      std::uint64_t off, n, src;
      if (w.size() != 7 || !number(w[1],i.a) || !number(w[2],off) || !number(w[3],n) || !number(w[4],i.b) ||
          !number(w[5],src) || w[6].front() != '@' || !number(std::string_view(w[6]).substr(1),i.line)) return bad();
      i.arith = std::make_pair(std::make_pair(true, off), std::make_pair(true, n));
      i.literal = static_cast<std::int64_t>(src);
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "path_facts") {
      // path_facts SLOT (M2c)
      unsigned slot;
      if (!parsed.entryRecord || parsed.factsSlot || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 2 ||
          !number(w[1],slot)) return bad();
      parsed.factsSlot = slot;
    } else if (w[0] == "input_value") {
      // input_value ORDINAL LOCAL SYMBOL (M2c): a declared `size` formal's local and symbol
      std::array<unsigned,3> v{};
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 ||
          !number(w[1],v[0]) || !number(w[2],v[1]) || !number(w[3],v[2])) return bad();
      if (std::find(parsed.providerInputs.begin(), parsed.providerInputs.end(),
                    std::make_pair(v[0], std::string("size"))) == parsed.providerInputs.end()) return bad();
      for (const auto& other : parsed.inputValues) if (other[0] == v[0]) return bad();
      parsed.inputValues.push_back(v);
    } else if (w[0] == "provider_input") {
      // provider_input ORDINAL size|byte_source: a further provider formal, in signature order
      unsigned ordinal;
      if (!parsed.entryRecord || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1],ordinal) || ordinal != parsed.providerInputs.size() + 1 ||
          (w[2] != "size" && w[2] != "byte_source")) return bad();
      parsed.providerInputs.emplace_back(ordinal, w[2]);
    } else if (w[0] == "local_entry" || w[0] == "formal_entry") {
      if (!parsed.scalarSignatureBits || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() < 2 || !number(w[1],index) || (index == 0) != (w[0] == "formal_entry") || parsed.localEntries.count(index)) return bad();
      auto& signature = parsed.localEntries[index];
      auto& formals = signature.parameters;
      signature.returnsVoid = w.size() > 2 && w[2] == "void";
      const size_t start = signature.returnsVoid ? 3 : 2;
      const bool typed = w.size() > start && w[start] == "params";
      if (signature.returnsVoid && !typed) return bad();
      if (!typed) formals.push_back({FormalUse::Int});
      for (size_t j = start + (typed ? 1 : 0); j < w.size(); ++j) {
        if (typed && w[j] == "int") { formals.push_back({FormalUse::Int}); continue; }
        FormalUse use = FormalUse::Place;
        if (typed) {
          const auto &kind = w[j++];
          if (j == w.size()) return bad();
          if (kind == "shared") use = FormalUse::Shared;
          else if (kind == "nullable_shared") use = FormalUse::NullableShared;
          else if (kind == "exclusive") use = FormalUse::Exclusive;
          else if (kind != "place") return bad();
        }
        unsigned slot;
        if (!number(w[j],slot)) return bad();
        formals.push_back({use,slot});
      }
    } else if (w[0] == "consume_child") {
      ChildFormal child{};
      if (w.size() != 7 || !parsed.slots.empty() || !parsed.blocks.empty() || !number(w[1],index) ||
          !parsed.localEntries.count(index) || parsed.localEntries.at(index).consumedChild ||
          !number(w[2],child.receiverOrdinal) || !number(w[3],child.record) || !number(w[4],child.member) ||
          !number(w[5],child.operandSlot) || !number(w[6],child.allocatorSlot)) return bad();
      parsed.localEntries.at(index).consumedChild = child;
    } else if (w[0] == "integer_record") {
      IntegerRecordLayout layout{};
      if (!parsed.scalarSignatureBits || parsed.integerRecord || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() < 6 || w.size() > 133 || !number(w[1],layout.record) || !number(w[2],layout.bytes) ||
          !number(w[3],layout.alignment) || !number(w[4],layout.intAlignment)) return bad();
      for (size_t j = 5; j < w.size(); ++j) {
        unsigned offset;
        if (!number(w[j],offset)) return bad();
        layout.offsets.push_back(offset);
        layout.members.push_back({"int", parsed.scalarSignatureBits, offset, layout.intAlignment});
      }
      parsed.integerRecord = std::move(layout);
    } else if (w[0] == "typed_record") {
      // typed_record REC BYTES ALIGN POINTER_BITS KIND:BITS:OFFSET:ALIGN...
      IntegerRecordLayout layout{};
      layout.typed = true;
      if (!parsed.scalarSignatureBits || parsed.integerRecord || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() < 6 || w.size() > 133 || !number(w[1],layout.record) || !number(w[2],layout.bytes) ||
          !number(w[3],layout.alignment) || !number(w[4],layout.pointerBits)) return bad();
      for (size_t j = 5; j < w.size(); ++j) {
        RecordMember m{};
        const auto& token = w[j];
        const auto a = token.find(':'), b = token.find(':', a == std::string::npos ? a : a + 1),
                   c = token.find(':', b == std::string::npos ? b : b + 1);
        if (a == std::string::npos || b == std::string::npos || c == std::string::npos ||
            token.find(':', c + 1) != std::string::npos) return bad();
        m.type = token.substr(0, a);
        if (!number(token.substr(a + 1, b - a - 1), m.bits) || !number(token.substr(b + 1, c - b - 1), m.offset) ||
            !number(token.substr(c + 1), m.alignment)) return bad();
        const bool integer = m.type == "int" || m.type == "uint" || m.type == "long" || m.type == "ulong" ||
                             m.type == "llong" || m.type == "ullong";
        if (!(integer || m.type == "ptr" || m.type == "desc" || m.type == "own" || m.type == "fn")) return bad();
        layout.members.push_back(m);
      }
      parsed.integerRecord = std::move(layout);
    } else if (w[0] == "owned_field") {
      // owned_field CHILD REC MEMBER: the child owner slot is the only representation of the member.
      unsigned child, record, member;
      if (!parsed.aggregate || parsed.aggregate->mode == PackageMode::Mutate ||
          !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 4 || !number(w[1],child) || !number(w[2],record) || !number(w[3],member) ||
          parsed.ownedFields.size() >= 128 ||
          std::any_of(parsed.ownedFields.begin(),parsed.ownedFields.end(),[&](const auto& e) {
              return e.second.first != record || e.second.second == member; }) ||
          !parsed.ownedFields.emplace(child,std::make_pair(record,member)).second) return bad();
    } else if (w[0] == "allocator_instance") {
      unsigned descriptor;
      if (!parsed.scalarSignatureBits || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 2 ||
          !number(w[1],descriptor) || !parsed.allocatorInstances.insert(descriptor).second) return bad();
    } else if (w[0] == "allocator_alignment") {
      unsigned allocator, alignment;
      if ((!parsed.integerRecord && !(parsed.aggregate && !parsed.aggregate->mode)) || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1],allocator) || !number(w[2],alignment) || !alignment ||
          !parsed.allocatorAlignments.emplace(allocator,alignment).second) return bad();
    } else if (w[0] == "nullable_shared") {
      NullableSharedInput input{};
      if (w.size() != 9 || parsed.sharedInput || parsed.scalarSignatureBits || !parsed.slots.empty() || !parsed.blocks.empty() ||
          !number(w[1],input.parameter) || !number(w[2],input.slot) ||
          !projection(w,3,input.resultField) || !number(w[8],input.onNull)) return bad();
      parsed.sharedInput = input;
    } else if (w[0] == "scalar_target" || w[0] == "scalar_term" || w[0] == "scalar_field" || w[0] == "scalar_extent" || w[0] == "scalar_initialized" || w[0] == "scalar_room" || w[0] == "scalar_result" || w[0] == "scalar_value") {
      if (!scalarDeclaration(parsed, w)) return bad();
    } else if (w[0] == "size_bits" || w[0] == "extent_literal" || w[0] == "view_range") {
      if (!parsed.slots.empty() || !parsed.blocks.empty()) return bad();
      if (w[0] == "size_bits") {
        if (w.size() != 2 || parsed.sizeBits || !number(w[1], parsed.sizeBits) ||
            (parsed.sizeBits != 32 && parsed.sizeBits != 64)) return bad();
      } else if (w[0] == "extent_literal") {
        ExtentLiteral literal{};
        if (w.size() != 3 || parsed.literals.size() >= 128 ||
            !number(w[1], literal.symbol) || !number(w[2], literal.bytes)) return bad();
        parsed.literals.push_back(literal);
      } else {
        ViewRange range{};
        if (w.size() != 5 || parsed.ranges.size() >= 128 || !number(w[1], range.view) ||
            !number(w[2], range.offset) || !number(w[3], range.length) ||
            (w[4] != "shared" && w[4] != "exclusive")) return bad();
        range.exclusive = w[4] == "exclusive";
        parsed.ranges.push_back(range);
      }
    } else if (w[0] == "initialized_through") {
      InitializedThrough claim{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1], claim.owner) || !number(w[2], claim.metadata) ||
          parsed.initializedThrough.size() >= 128) return bad();
      parsed.initializedThrough.push_back(claim);
    } else if (w[0] == "resize_size") {
      ResizeSize request{};
      if (!parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1], request.block) || !number(w[2], request.metadata) ||
          parsed.resizeSizes.size() >= 128) return bad();
      parsed.resizeSizes.push_back(request);
    } else if (w[0] == "view_index") {
      ViewIndex binding{};
      if (!parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1], binding.view) || !number(w[2], binding.metadata) ||
          parsed.indices.size() >= 128) return bad();
      parsed.indices.push_back(binding);
    } else if (w[0] == "metadata_result") {
      MetadataResult claim{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 3 ||
          !number(w[1], claim.slot) || !number(w[2], claim.symbol) ||
          parsed.metadataResults.size() >= 128) return bad();
      parsed.metadataResults.push_back(claim);
    } else if (w[0] == "prefix_result") {
      PrefixResult claim{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 ||
          !number(w[1], claim.owner) || !number(w[2], claim.symbol) || !number(w[3], claim.bytes) ||
          parsed.prefixes.size() >= 128) return bad();
      parsed.prefixes.push_back(claim);
    } else if (w[0] == "extent_relation") {
      ExtentRelation r{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 ||
          !number(w[1], r.field) || !number(w[2], r.metadata) || !number(w[3], r.symbol) ||
          parsed.aggregate->extents.size() >= 128) return bad();
      parsed.aggregate->extents.push_back(r);
    } else if (w[0] == "aggregate_storage" || w[0] == "aggregate_result" || w[0] == "aggregate_mut" || w[0] == "aggregate_drop" ||
               w[0] == "aggregate_borrow") {
      AggregateResult result;
      if (w.size() < 4 || parsed.aggregate || !parsed.interfaceLayout.empty() ||
          !parsed.blocks.empty() || !parsed.slots.empty() || !number(w[1], result.root))
        return bad();
      if (w[2] != "default") {
        if (!number(w[2], index)) return bad();
        result.allocator = index;
      }
      for (size_t n = 3; n < w.size(); ++n) {
        if (!number(w[n], index)) return bad();
        result.fields.push_back(index);
      }
      if (w[0] == "aggregate_storage") result.mode.reset();
      if (w[0] == "aggregate_mut") result.mode = PackageMode::Mutate;
      if (w[0] == "aggregate_drop" || w[0] == "aggregate_borrow") result.mode = PackageMode::Consume;
      parsed.borrowShape = w[0] == "aggregate_borrow";
      parsed.aggregate = std::move(result);
    } else if (w[0] == "first_member") {
      if (!parsed.aggregate || parsed.firstMember || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 5 || w[4] != "0") return bad();
      parsed.firstMember = FirstMember{w[1], w[2], w[3]};
    } else if (w[0] == "interface_result") {
      if (w.size() != 4 || parsed.aggregate || !parsed.blocks.empty() || !parsed.slots.empty() ||
          !parsed.interfaceLayout.empty()) return bad();
      parsed.interfaceLayout = w[1];
      parsed.interfaceMember = w[2];
      parsed.interfaceType = w[3];
    } else if (w[0] == "slot") {
      if (!parsed.blocks.empty() || w.size() != 3 || !number(w[1], index) ||
          index != parsed.slots.size() || index >= 128 ||
          (w[2] != "owner" && w[2] != "loan" && w[2] != "region" &&
           w[2] != "child" && w[2] != "allocator" && w[2] != "symbol" && w[2] != "extent" && w[2] != "view" &&
           w[2] != "facts"))
        return bad();
      parsed.slots.push_back({w[1], w[2] == "owner"    ? Kind::Owner
                                    : w[2] == "loan"   ? Kind::Loan
                                    : w[2] == "region" ? Kind::Region
                                                       : w[2] == "child" ? Kind::Child : w[2] == "symbol" ? Kind::Symbol : w[2] == "extent" ? Kind::Extent : w[2] == "view" ? Kind::View :
                                                         w[2] == "facts" ? Kind::Facts : Kind::Allocator});
    } else if (w[0] == "block") {
      if (!terminated || w.size() != 2 || !number(w[1], index) ||
          index != parsed.blocks.size() || index >= 8192)
        return bad();
      parsed.blocks.emplace_back();
      terminated = false;
    } else if (terminated) {
      return bad();
    } else if (w[0] == "call_local" || w[0] == "argument_int") {
      const bool call = w[0] == "call_local";
      Instruction i{call ? Op::CallLocal : Op::ArgumentInt,0};
      if ((call ? w.size() < 4 : (w.size() != 2 && w.size() != 3)) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      if (call) {
        if (!number(w[1],i.a)) return bad();
        const bool typed = w[2] == "args";
        size_t j = typed ? 3 : 2;
        while (j < w.size()-1) {
          const bool scalar = typed ? w[j++] == "int" : i.arguments.empty();
          if (scalar) {
            DefinitionSite site{};
            if (j+1 >= w.size()-1 || !number(w[j],site.block) || !number(w[j+1],site.instruction)) return bad();
            j += 2;
            i.arguments.emplace_back(site);
          } else {
            unsigned slot;
            if ((typed && w[j-1] != "place") || j >= w.size()-1 || !number(w[j++],slot)) return bad();
            i.arguments.emplace_back(slot);
          }
        }
      } else if (w.size() == 3 && !number(w[1],i.a)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "not_equal_int") {
      Instruction i{Op::NotEqualInt,0};
      std::array<DefinitionSite,2> sites{};
      if (w.size() != 6 || !number(w[1],sites[0].block) || !number(w[2],sites[0].instruction) ||
          !number(w[3],sites[1].block) || !number(w[4],sites[1].instruction) ||
          w[5].front() != '@' || !number(std::string_view(w[5]).substr(1),i.line)) return bad();
      i.operands = sites;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "define_int") {
      Instruction i{Op::DefineInt,0};
      std::int64_t value;
      if (w.size() != 3 || !number(w[1],value) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1),i.line)) return bad();
      i.literal = value;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "destroy_sized_value") {
      Instruction i{Op::DestroySizedValue,0};
      DefinitionSite site{};
      if (w.size() != 6 || !number(w[1],i.a) || !number(w[2],i.b) ||
          !number(w[3],site.block) || !number(w[4],site.instruction) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.value = site;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "release_sized" && w.size() == 12 && w[3] == "member") {
      // release_sized owner descriptor member REC MEMBER TYPE BITS BITOFF offset-block offset-index @line:
      // the release size is the record's related extent member, not an executed value.
      Instruction i{Op::ReleaseSized,0};
      IntProjection field{};
      DefinitionSite offset{};
      if (!number(w[1],i.a) || !number(w[2],i.b) || !projection(w,4,field) ||
          !number(w[9],offset.block) || !number(w[10],offset.instruction) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.projection = field;
      i.offset = offset;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "release_sized") {
      // release_sized owner descriptor size-block size-index offset-block offset-index @line
      Instruction i{Op::ReleaseSized,0};
      DefinitionSite size{}, offset{};
      if (w.size() != 8 || !number(w[1],i.a) || !number(w[2],i.b) ||
          !number(w[3],size.block) || !number(w[4],size.instruction) ||
          !number(w[5],offset.block) || !number(w[6],offset.instruction) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.value = size;
      i.offset = offset;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "allocator_copy" || w[0] == "allocator_require" || w[0] == "allocator_invalidate") {
      const bool copy = w[0] != "allocator_invalidate";
      Instruction i{w[0] == "allocator_copy" ? Op::AllocatorCopy : w[0] == "allocator_require" ? Op::AllocatorRequire : Op::AllocatorInvalidate,0};
      if (w.size() != (copy ? 4u : 3u) || !number(w[1],i.a) || (copy && !number(w[2],i.b)) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "store_root" || w[0] == "load_root") {
      const bool store = w[0] == "store_root";
      Instruction i{store ? Op::StoreRoot : Op::LoadRoot,0};
      RootScalarPlace place{};
      if (w.size() != (store ? 11u : 9u) || !number(w[1],i.a) || !number(w[2],place.field.receiver) ||
          !number(w[3],place.field.record) || !number(w[4],place.field.member) || w[5] != "int" ||
          !number(w[6],place.bits) || !number(w[7],place.alignment) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      if (store) {
        DefinitionSite rhs{};
        if (!number(w[8],rhs.block) || !number(w[9],rhs.instruction)) return bad();
        i.value = rhs;
      }
      i.rootScalar = place;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "store_member" || w[0] == "load_member") {
      const bool store = w[0] == "store_member";
      Instruction i{store ? Op::StoreMember : Op::LoadMember,0};
      IntProjection field{};
      if (w.size() != (store ? 10u : 8u) || !number(w[1],i.a) || !projection(w,2,field) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.projection = field;
      if (store) {
        DefinitionSite rhs{};
        if (!number(w[7],rhs.block) || !number(w[8],rhs.instruction)) return bad();
        i.value = rhs;
      }
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "store_descriptor" || w[0] == "load_descriptor") {
      // store_descriptor SLOT REC MEMBER BIT_OFFSET STORAGE @L
      // load_descriptor LOAN REC MEMBER BIT_OFFSET STORAGE @L
      Instruction i{w[0] == "store_descriptor" ? Op::StoreDescriptor : Op::LoadDescriptor,0};
      IntProjection field{};
      field.type = "desc";
      field.bits = 0;
      if (w.size() != 7 || !number(w[1],i.a) || !number(w[2],field.record) || !number(w[3],field.member) ||
          !number(w[4],field.bitOffset) || !number(w[5],i.b) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.projection = field;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "store_pointer" || w[0] == "test_pointer") {
      // store_pointer SLOT REC MEMBER BIT_OFFSET null|nonnull @L
      // test_pointer LOAN REC MEMBER BIT_OFFSET @L
      const bool store = w[0] == "store_pointer";
      Instruction i{store ? Op::StorePointer : Op::TestPointer,0};
      IntProjection field{};
      field.type = "ptr";
      field.bits = 0;
      if (w.size() != (store ? 7u : 6u) || !number(w[1],i.a) || !number(w[2],field.record) ||
          !number(w[3],field.member) || !number(w[4],field.bitOffset) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      if (store) {
        if (w[5] == "null") i.literal = 0;
        else if (w[5] == "nonnull") i.literal = 1;
        else return bad();
      }
      i.projection = field;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "read_field") {
      Instruction i{Op::ReadField,0};
      IntProjection f{};
      if (w.size() != 8 || !number(w[1],i.a) || !projection(w,2,f) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.projection = f;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "return_value" || w[0] == "return_int") {
      auto& block = parsed.blocks.back();
      if (w[0] == "return_value") {
        unsigned pc, definition;
        if (w.size() != 3 || !number(w[1],pc) || pc >= parsed.blocks.size() ||
            !number(w[2],definition)) return bad();
        block.scalarReturn = DefinitionSite{pc,definition};
      } else {
        std::int64_t literal;
        if (w.size() != 2 || !number(w[1],literal)) return bad();
        block.scalarReturn = literal;
      }
      terminated = true;
    } else if (w[0] == "unreachable") {
      if (!parsed.scalars || w.size()!=1 || !parsed.blocks.back().instructions.empty()) return bad();
      parsed.blocks.back().unreachable=true;
      terminated=true;
    } else if (w[0] == "branch_value") {
      DefinitionSite condition{};
      unsigned yes,no;
      if (w.size() != 5 || !number(w[1],condition.block) || !number(w[2],condition.instruction) ||
          !number(w[3],yes) || !number(w[4],no)) return bad();
      parsed.blocks.back().valueCondition = condition;
      parsed.blocks.back().successors = {yes,no};
      terminated = true;
    } else if (w[0] == "scalar_branch") {
      if (!parsed.scalars || w.size() != 7) return bad();
      ScalarBranch b{w[1],0,0,0,0,w[6]};
      if (!number(w[2],b.left) || !number(w[3],b.right) || !number(w[4],b.yes) ||
          !number(w[5],b.no) || !validScalarBranch(*parsed.scalars,b)) return bad();
      auto& block = parsed.blocks.back();
      if (b.mask != "false") block.successors.push_back(b.yes);
      if (b.mask != "true") block.successors.push_back(b.no);
      block.scalarBranch = std::move(b);
      terminated = true;
    } else if (w[0] == "try_resize") {
      auto& block = parsed.blocks.back();
      unsigned yes, no;
      if (w.size() != 9 || !number(w[1], block.slot) || !number(w[2], block.destination) ||
          !number(w[3], block.allocator) || !number(w[4], block.extent) ||
          (w[5] != "preserve" && w[5] != "consume") || w[6].front() != '@' ||
          !number(std::string_view(w[6]).substr(1), block.line) || !number(w[7],yes) || !number(w[8],no))
        return bad();
      block.guard = Guard::Resize;
      block.resizeFailure = w[5] == "preserve" ? ResizeFailure::Preserve : ResizeFailure::Consume;
      block.successors = {yes,no};
      terminated = true;
    } else if (w[0] == "resize_child") {
      // M3: resize_child CHILD TMP ALLOC OLD NEW @L yes no
      auto& block = parsed.blocks.back();
      unsigned yes, no;
      if (w.size() != 9 || !number(w[1], block.slot) || !number(w[2], block.destination) ||
          !number(w[3], block.allocator) || !number(w[4], block.extent) || !number(w[5], block.request) ||
          w[6].front() != '@' || !number(std::string_view(w[6]).substr(1), block.line) ||
          !number(w[7],yes) || !number(w[8],no))
        return bad();
      block.guard = Guard::ResizeChild;
      block.successors = {yes,no};
      terminated = true;
    } else if (w[0] == "try_replace") {
      auto& block = parsed.blocks.back();
      unsigned yes, no;
      const unsigned loc = parsed.scalars ? 6 : 5;
      if (w.size() != loc+3 || !number(w[1], block.slot) || !number(w[2], block.destination) ||
          !number(w[3], block.allocator) || !number(w[4], block.extent) || w[loc].front() != '@' ||
          !number(std::string_view(w[loc]).substr(1), block.line) || !number(w[loc+1], yes) || !number(w[loc+2], no))
        return bad();
      if (parsed.scalars) {
        unsigned id;
        if (!number(w[5], id)) return bad();
        block.byteTerm = id;
      }
      block.guard = Guard::Replace;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "init_bytes" || w[0] == "scalar_eval" || w[0] == "set_null") {
      Instruction i{w[0] == "init_bytes" ? Op::InitBytes : w[0] == "set_null" ? Op::SetNull : Op::ScalarEval, 0};
      if (w.size() != 3 || !number(w[1], i.a) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "view_bind" || w[0] == "view_park" || w[0] == "view_resume") {
      Instruction i{w[0] == "view_bind" ? Op::ViewBind : w[0] == "view_park" ? Op::ViewPark : Op::ViewResume, 0};
      if (w.size() != (i.op == Op::ViewBind ? 4u : 3u) || !number(w[1], i.a) ||
          (i.op == Op::ViewBind && !number(w[2], i.b)) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "scalar_slice" || w[0] == "scalar_slice_read") {
      const bool read = w[0] == "scalar_slice_read";
      Instruction i{read ? Op::ScalarSliceRead : Op::ScalarSlice, 0};
      if (w.size() != (read ? 7u : 6u) || !number(w[1], i.a) || !number(w[2], i.b) ||
          !number(w[3], i.endTerm) || !number(w[4], i.lengthTerm) ||
          (read && !number(w[5], i.indexTerm)) || w.back().front() != '@' || !number(std::string_view(w.back()).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "scalar_byte_read" || w[0] == "scalar_byte_write") {
      Instruction i{w[0] == "scalar_byte_read" ? Op::ScalarByteRead : Op::ScalarByteWrite, 0};
      if (w.size() != 5 || !number(w[1], i.a) || !number(w[2], i.b) ||
          !number(w[3], i.endTerm) || w[4].front() != '@' ||
          !number(std::string_view(w[4]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "extent_set" || w[0] == "scalar_store" || w[0] == "scalar_load") {
      Instruction i{w[0] == "extent_set" ? Op::ExtentSet : w[0] == "scalar_store" ? Op::ScalarStore : Op::ScalarLoad, 0};
      if (w.size() != 4 || !number(w[1], i.a) || !number(w[2], i.b) || w[3].front() != '@' ||
          !number(std::string_view(w[3]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "try_alloc" || w[0] == "try_alloc_with" || w[0] == "try_alloc_sized" || w[0] == "present") {
      auto &block = parsed.blocks.back();
      unsigned yes, no;
      const bool sized = w[0] == "try_alloc_sized";
      const bool withAllocator = sized || w[0] == "try_alloc_with";
      const bool typedCreate = parsed.scalars && w[0] == "try_alloc_with";
      const bool projected = sized && w.size() > 4 && w[4] == "field";
      const size_t loc = projected ? 8 : typedCreate ? 5 : sized ? 4 : withAllocator ? 3 : 2;
      if (w.size() != loc + 3 || !number(w[1], block.slot) ||
          (withAllocator && !number(w[2], block.allocator)) || (sized && !number(w[3], block.extent)) || w[loc].front() != '@' ||
          !number(std::string_view(w[loc]).substr(1), block.line) ||
          !number(w[loc + 1], yes) || !number(w[loc + 2], no))
        return bad();
      if (projected) {
        OwnedFieldDestination field{};
        if (!number(w[5],field.receiver) || !number(w[6],field.record) ||
            !number(w[7],field.member)) return bad();
        block.allocationField = field;
      }
      if (typedCreate) {
        unsigned term;
        if (!number(w[3],term) || (w[4] != "zero_allowed" && w[4] != "positive")) return bad();
        block.byteTerm = term;
        block.positiveRequest = w[4] == "positive";
      }
      block.guard = sized ? Guard::TryAllocSized : withAllocator ? Guard::TryAllocWith :
          w[0] == "try_alloc" ? Guard::TryAlloc : Guard::Present;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "return" || w[0] == "edges") {
      if ((w[0] == "return") != (w.size() == 1))
        return bad();
      for (size_t n = 1; n < w.size(); ++n) {
        if (!number(w[n], index))
          return bad();
        parsed.blocks.back().successors.push_back(index);
      }
      terminated = true;
    } else if (w[0] == "export_aggregate") {
      unsigned location;
      if (w.size() != 3 || !number(w[1], index) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), location)) return bad();
      parsed.blocks.back().instructions.push_back({Op::ExportAggregate, index, 0, location});
    } else if (w[0] == "export_record") {
      unsigned location;
      if (w.size() != 3 || !number(w[1], index) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), location)) return bad();
      parsed.blocks.back().instructions.push_back({Op::ExportRecord, index, 0, location});
    } else if (w[0] == "value_input" || w[0] == "value_set") {
      // value_input VALUE TOKEN @L; value_set VALUE SOURCE @L
      Instruction i{w[0] == "value_input" ? Op::ValueInput : Op::ValueSet, 0};
      if (w.size() != 4 || !number(w[1], i.a) || !number(w[2], i.b) || w[3].front() != '@' ||
          !number(std::string_view(w[3]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "value_add" || w[0] == "value_sub" || w[0] == "value_mul" || w[0] == "value_div") {
      // value_mul|value_div LOCAL A c:K SYMBOL @L (M2d): the factor or divisor K a constant.
      // value_add|value_sub LOCAL A B SYMBOL @L, each operand v:SLOT or c:CONSTANT (M2c)
      const bool scale = w[0] == "value_mul" || w[0] == "value_div";
      Instruction i{scale ? Op::ValueScale : Op::ValueArith, 0};
      auto operand = [&](const std::string& text, std::pair<bool,std::uint64_t>& o) {
        if (text.size() < 3 || text[1] != ':' || (text[0] != 'v' && text[0] != 'c')) return false;
        o.first = text[0] == 'v';
        return number(text.substr(2), o.second);
      };
      std::pair<bool,std::uint64_t> l{}, r{};
      if (w.size() != 6 || !number(w[1],i.a) || !operand(w[2],l) || !operand(w[3],r) || !number(w[4],i.b) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      if (scale && r.first) return bad();  // the factor or divisor is a constant (M2d)
      i.arith = std::make_pair(l, r);
      i.add = w[0] == "value_add";
      i.mul = w[0] == "value_mul";
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "load_value") {
      // load_value LOAN REC MEMBER BIT_OFFSET VALUE SYMBOL @L (M2b)
      Instruction i{Op::LoadValue, 0};
      IntProjection field{};
      field.type = "value";
      unsigned symbol;
      if (w.size() != 8 || !number(w[1],i.a) || !number(w[2],field.record) || !number(w[3],field.member) ||
          !number(w[4],field.bitOffset) || !number(w[5],i.b) || !number(w[6],symbol) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      i.literal = symbol;
      i.projection = field;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "store_value" || w[0] == "store_function") {
      // store_value OWNER REC MEMBER BIT_OFFSET VALUE @L; store_function OWNER REC MEMBER BIT_OFFSET ID @L
      const bool value = w[0] == "store_value";
      Instruction i{value ? Op::StoreValue : Op::StoreFunction, 0};
      IntProjection field{};
      field.type = value ? "value" : "fn";
      unsigned operand;
      if (w.size() != 7 || !number(w[1],i.a) || !number(w[2],field.record) || !number(w[3],field.member) ||
          !number(w[4],field.bitOffset) || !number(w[5],operand) ||
          w.back().front() != '@' || !number(std::string_view(w.back()).substr(1),i.line)) return bad();
      if (value) i.b = operand; else i.literal = operand;
      i.projection = field;
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "query") {
      // query DESCRIPTOR @L yes no: a pure query of a descriptor; both edges.
      auto& block = parsed.blocks.back();
      unsigned yes, no;
      if (w.size() != 5 || !number(w[1], block.slot) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), block.line) || !number(w[3], yes) || !number(w[4], no)) return bad();
      block.guard = Guard::Query;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "compare_branch") {
      // compare_branch OP LEFT RIGHT @L yes no, each operand v:SLOT or c:CONSTANT
      auto& block = parsed.blocks.back();
      CompareBranch c{w.size() > 1 ? w[1] : "", {}, {}};
      auto operand = [&](const std::string& text, CompareOperand& o) {
        if (text.size() < 3 || text[1] != ':' || (text[0] != 'v' && text[0] != 'c')) return false;
        o.slot = text[0] == 'v';
        return number(text.substr(2), o.value);
      };
      unsigned yes, no;
      if (w.size() != 7 || (c.op != "gt" && c.op != "ge" && c.op != "lt" && c.op != "le" && c.op != "eq" && c.op != "ne") ||
          !operand(w[2], c.left) || !operand(w[3], c.right) || w[4].front() != '@' ||
          !number(std::string_view(w[4]).substr(1), block.line) || !number(w[5], yes) || !number(w[6], no)) return bad();
      block.guard = Guard::Compare;
      block.compare = c;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "export_null") {
      unsigned location;
      if (w.size() != 2 || w[1].front() != '@' ||
          !number(std::string_view(w[1]).substr(1), location)) return bad();
      parsed.blocks.back().instructions.push_back({Op::ExportNull, 0, 0, location});
    } else {
      static constexpr std::string_view names[]{
          "alloc", "move", "destroy", "shared",       "exclusive",
          "end",   "read", "write",   "region_alloc", "reset", "destroy_with", "export", "export_with"};
      unsigned op = 0;
      while (op < std::size(names) && names[op] != w[0])
        ++op;
      if (op == std::size(names))
        return bad();
      Instruction i{static_cast<Op>(op), 0};
      bool binary = i.op == Op::Move || i.op == Op::Shared ||
                    i.op == Op::Exclusive || i.op == Op::RegionAlloc || i.op == Op::DestroyWith || i.op == Op::ExportWith;
      if (w.size() != (binary ? 4u : 3u) || !number(w[1], i.a) ||
          (binary && !number(w[2], i.b)) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1), i.line))
        return bad();
      parsed.blocks.back().instructions.push_back(i);
    }
  }
  if (stream.bad() || !terminated || parsed.blocks.empty())
    return bad();
  if (auto form = checkInstructionForms(parsed); !form.code.empty()) return form;
  output = std::move(parsed);
  return {};
}
} // namespace crust
