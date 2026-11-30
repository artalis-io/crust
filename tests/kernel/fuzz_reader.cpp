#include "reader.hpp"
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <sstream>

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  if (size > 65536)
    return 0;
  std::string bytes(reinterpret_cast<const char *>(data), size);
  std::istringstream stream(bytes);
  crust::Program program;
  if (!crust::parse(stream, program).code.empty())
    return 0;
  auto text = crust::dump(program);
  std::istringstream serialized(text);
  crust::Program copy;
  if (!crust::parse(serialized, copy).code.empty() ||
      crust::dump(copy) != text ||
      crust::verify(program).code != crust::verify(copy).code)
    std::abort();
  return 0;
}
