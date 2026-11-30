#include "reader.hpp"
#include <iostream>

int main() {
  crust::Program program;
  auto result = crust::parse(std::cin, program);
  if (result.code.empty())
    result = crust::verify(program);
  if (result.code.empty()) {
    std::cout << "verified\n";
    return 0;
  }
  std::cerr << result.code << ' ' << result.line << ' ' << result.message
            << '\n';
  return result.code.substr(0, 3) == "CR9" ? 2 : 1;
}
