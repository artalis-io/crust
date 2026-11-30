#include "database.hpp"
#include "llvm/Support/JSON.h"
#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <vector>

namespace crust {
namespace {
namespace fs = std::filesystem;
using Error = std::optional<std::string>;

std::optional<std::string> readBounded(const fs::path &path, size_t limit) {
  std::error_code ec;
  if (!fs::is_regular_file(path, ec))
    return {};
  std::ifstream in(path, std::ios::binary);
  std::string bytes(limit + 1, '\0');
  if (!in)
    return {};
  in.read(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  if (in.bad() || !in.eof())
    return {};
  bytes.resize(static_cast<size_t>(in.gcount()));
  return bytes;
}

// Reject duplicate keys before the JSON library collapses the object. This
// profile has exactly one object, with three unescaped ASCII field names.
bool boundedShape(const std::string &bytes) {
  unsigned count = 0;
  int depth = 0;
  for (size_t i = 0; i < bytes.size(); ++i) {
    if (bytes[i] == '[' || bytes[i] == '{')
      ++depth;
    if (bytes[i] == ']' || bytes[i] == '}')
      --depth;
    if (depth < 0 || depth > 3)
      return false;
    if (bytes[i] != '"')
      continue;
    const size_t start = ++i;
    while (i < bytes.size() && bytes[i] != '"') {
      if (bytes[i] == '\\')
        ++i;
      ++i;
    }
    if (i >= bytes.size())
      return false;
    auto next = bytes.find_first_not_of(" \t\n\r", i + 1);
    if (next == std::string::npos || bytes[next] != ':')
      continue;
    auto key = bytes.substr(start, i - start);
    if (key != "arguments" && key != "directory" && key != "file")
      return false;
    ++count;
  }
  return count == 3 && depth == 0;
}

bool ordinaryPath(const std::string &text) {
  return !text.empty() && text.front() != '-' && text.front() != '@' &&
         text.find('\0') == std::string::npos;
}
} // namespace

Error validateDatabase(const std::string &directory,
                       const std::string &source, const std::string &publicHeader) {
  auto bytes =
      readBounded(fs::path(directory) / "compile_commands.json", 65536);
  if (!bytes || !boundedShape(*bytes))
    return "expected one bounded arguments-only database entry";
  auto json = llvm::json::parse(*bytes);
  if (!json) {
    llvm::consumeError(json.takeError());
    return "invalid compilation database JSON";
  }
  auto *entries = json->getAsArray();
  auto *entry = entries && entries->size() == 1 ? entries->front().getAsObject()
                                                : nullptr;
  if (!entry || entry->size() != 3)
    return "expected exactly one database entry";
  auto cwd = entry->getString("directory");
  auto file = entry->getString("file");
  auto *items = entry->getArray("arguments");
  if (!cwd || !file || !items || !ordinaryPath(cwd->str()) ||
      !ordinaryPath(file->str()) || !fs::path(cwd->str()).is_absolute())
    return "invalid directory, file or arguments";
  std::vector<std::string> args;
  for (const auto &item : *items) {
    auto word = item.getAsString();
    if (!word)
      return "expected argument strings";
    args.push_back(word->str());
  }
  const std::array<std::string, 8> prefix{CRUST_CLANG_DRIVER,
                                          "--no-default-config",
                                          "-xc",
                                          "-std=c11",
                                          "-pedantic-errors",
                                          "-Werror",
                                          "-nostdinc",
                                          "-I"};
  if ((args.size() != 11 && args.size() != 13) ||
      !std::equal(prefix.begin(), prefix.end(), args.begin()) ||
      !ordinaryPath(args[8]) || args[9] != "-c" || args[10] != file->str() ||
      (args.size() == 13 && (args[11] != "-o" || !ordinaryPath(args[12]))))
    return "arguments differ from the supported fixed C11 profile";
  fs::path base(cwd->str());
  fs::path mainFile = base / file->str();
  std::error_code ec;
  if (!fs::is_directory(base, ec) || ec ||
      !fs::equivalent(mainFile, source, ec) || ec)
    return "database source or directory does not match";
  // Hard links in different directories can select different quoted headers.
  auto sourceDir = fs::absolute(source, ec).parent_path();
  if (ec || !fs::equivalent(mainFile.parent_path(), sourceDir, ec) || ec)
    return "source and database entry have different include directories";
  fs::path localHeader = mainFile.parent_path() / "crust.h";
  bool shadows = fs::exists(localHeader, ec);
  if (ec)
    return "cannot resolve local include";
  auto header = readBounded(shadows ? localHeader : base / args[8] / "crust.h",
                            publicHeader.size()+1);
  if (!header || *header != publicHeader)
    return "production crust.h differs from bundled header";
  return {};
}
} // namespace crust
