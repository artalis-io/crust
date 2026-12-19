#include "reader.hpp"
#include <algorithm>
#include <iostream>
#include <fstream>
#include <charconv>

int main(int argc, char** argv) {
  if (argc == 4 && std::string(argv[1]) == "--compose") {
    // Checked provider composition: an exported-record construction and a
    // consumed-record provider. Exit 0 accepted, 1 rejected, 2 unsupported.
    crust::Program producer, consumer;
    std::ifstream a(argv[2]), b(argv[3]);
    if (!a || !b) { std::cerr << "CR900 0 unreadable composition input\n"; return 2; }
    auto parsed = crust::parse(a, producer);
    if (parsed.code.empty()) parsed = crust::parse(b, consumer);
    if (!parsed.code.empty()) {
      std::cout << "{\"verdict\":\"unsupported\"}\n";
      std::cerr << parsed.code << ' ' << parsed.line << ' ' << parsed.message << '\n';
      return 2;
    }
    std::string report;
    const auto result = crust::compose(producer, consumer, report);
    std::cout << report;
    if (result.code.empty()) return 0;
    std::cerr << result.code << ' ' << result.line << ' ' << result.message << '\n';
    return result.code.substr(0, 3) == "CR9" ? 2 : 1;
  }
  if (argc == 4 && std::string(argv[1]) == "--closure") {
    // L1 contract closure: exit 0 accepted, 1 rejected, 2 unsupported.
    crust::Program producer, consumer;
    std::ifstream a(argv[2]), b(argv[3]);
    if (!a || !b) { std::cerr << "CR900 0 unreadable closure input\n"; return 2; }
    auto parsed = crust::parse(a, producer);
    if (parsed.code.empty()) parsed = crust::parse(b, consumer);
    if (!parsed.code.empty()) {
      std::cout << "{\"verdict\":\"unsupported\"}\n";
      std::cerr << parsed.code << ' ' << parsed.line << ' ' << parsed.message << '\n';
      return 2;
    }
    std::string report;
    const auto result = crust::closure(producer, consumer, report);
    std::cout << report;
    if (result.code.empty()) return 0;
    std::cerr << result.code << ' ' << result.line << ' ' << result.message << '\n';
    return result.code.substr(0, 3) == "CR9" ? 2 : 1;
  }
  if (argc == 3 && std::string(argv[1]) == "--dispatch-summary") {
    // L3b: a provider's summary (Lean dispatch-summary): its outcome classes.
    crust::Program provider;
    std::ifstream in(argv[2]);
    if (!in || !crust::parse(in, provider).code.empty()) { std::cout << "{\"summary\":\"unsupported\"}\n"; return 2; }
    const auto S = crust::summaryOf(provider);
    if (!S) { std::cout << "{\"summary\":\"refused\"}\n"; return 1; }
    for (const auto& cl : S->classes) {
      auto unchanged = cl.unchanged;
      std::sort(unchanged.begin(), unchanged.end());
      std::cout << "{\"value\":\"" << (cl.value ? std::to_string(*cl.value) : std::string("void")) << "\",\"child\":\""
                << (cl.child == crust::ChildOutcome::Preserve ? "preserve" : cl.child == crust::ChildOutcome::Replace ? "replace" : "null")
                << "\",\"entry\":\"" << (cl.entryNull ? "null" : "live") << "\",\"unchanged\":[";
      for (size_t k = 0; k < unchanged.size(); ++k) std::cout << (k ? "," : "") << unchanged[k];
      std::cout << "]}\n";
    }
    std::cout << "{\"summary\":\"accepted\"}\n";
    return 0;
  }
  if (argc == 3 && std::string(argv[1]) == "--nullable-summary") {
    // M1.2: a nullable-entry provider's summary (Lean nullable-summary), by nullableSummaryOf itself.
    crust::Program provider;
    std::ifstream in(argv[2]);
    if (!in || !crust::parse(in, provider).code.empty()) { std::cout << "{\"summary\":\"unsupported\"}\n"; return 2; }
    const auto N = crust::nullableSummaryOf(provider);
    if (!N) { std::cout << "{\"summary\":\"refused\"}\n"; return 1; }
    for (const auto& v : N->nullValues)
      std::cout << "{\"null_value\":\"" << (v ? std::to_string(*v) : std::string("void")) << "\"}\n";
    for (const auto& cl : N->live.classes) {
      auto unchanged = cl.unchanged;
      std::sort(unchanged.begin(), unchanged.end());
      std::cout << "{\"value\":\"" << (cl.value ? std::to_string(*cl.value) : std::string("void")) << "\",\"child\":\""
                << (cl.child == crust::ChildOutcome::Preserve ? "preserve" : cl.child == crust::ChildOutcome::Replace ? "replace" : "null")
                << "\",\"entry\":\"" << (cl.entryNull ? "null" : "live") << "\",\"unchanged\":[";
      for (size_t k = 0; k < unchanged.size(); ++k) std::cout << (k ? "," : "") << unchanged[k];
      std::cout << "]}\n";
    }
    std::cout << "{\"summary\":\"accepted\"}\n";
    return 0;
  }
  if (argc == 2 && std::string(argv[1]) == "--close-rows") {
    const auto verdict = crust::closeProbe(std::cin);
    std::cout << verdict << '\n';
    return verdict == "infeasible" ? 0 : verdict == "undecided" ? 1 : 2;
  }
  if (argc == 2 && std::string(argv[1]) == "--entails-rows") {
    const auto verdict = crust::entailsProbe(std::cin);
    std::cout << verdict << '\n';
    return verdict == "malformed" ? 2 : verdict == "undecided" ? 1 : 0;
  }
  if (argc == 2 && std::string(argv[1]) == "--borrow-exits") {
    crust::Program program;
    auto parsed = crust::parse(std::cin, program);
    if (!parsed.code.empty()) {
      std::cout << "{\"verdict\":\"unsupported\"}\n";
      return 2;
    }
    std::string report;
    const auto result = crust::borrowExits(program, report);
    std::cout << report;
    return result.code.empty() ? 0 : result.code.substr(0, 3) == "CR9" ? 2 : 1;
  }
  const bool emitWitness = argc == 2 && std::string(argv[1]) == "--witness";
  const bool ownershipOnly = argc == 2 && std::string(argv[1]) == "--ownership";
  const bool roundTrip = argc == 2 && std::string(argv[1]) == "--dump";
  std::optional<std::int64_t> expected;
  if (argc == 3 && std::string_view(argv[1]) == "--expect-return") {
    std::string_view digits(argv[2]);
    std::int64_t value;
    auto parsed = std::from_chars(digits.begin(),digits.end(),value);
    if (parsed.ec != std::errc{} || parsed.ptr != digits.end()) return 2;
    expected = value;
  }
  if (!expected && argc != 1 && !emitWitness && !ownershipOnly && !roundTrip) {
    std::cerr << "usage: crust-ir [--ownership|--witness|--dump|--expect-return INTEGER|--compose PRODUCER CONSUMER|--closure PRODUCER CONSUMER]\n";
    return 2;
  }
  std::string witness;
  crust::Program program;
  auto result = crust::parse(std::cin, program);
  if (result.code.empty() && roundTrip) {
    std::cout << crust::dump(program);
    return 0;
  }
  if (result.code.empty())
    result = emitWitness ? crust::verifyWithWitness(program, witness) :
        ownershipOnly ? crust::verifyOwnership(program) : crust::verify(program,expected);
  if (result.code.empty()) {
    if (emitWitness) std::cout << witness;
    else if (program.scalarSignatureBits) std::cout << "native-invocation-checked\n";
    else if (program.scalars) std::cout << "ownership-conditional-on-arithmetic\n";
    else std::cout << "verified\n";
    return 0;
  }
  std::cerr << result.code << ' ' << result.line << ' ' << result.message
            << '\n';
  return result.code.substr(0, 3) == "CR9" ? 2 : 1;
}
