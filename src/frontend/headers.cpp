#include "headers.hpp"
#include <fstream>
#include <set>
#include <sstream>

namespace {

bool guardName(const std::string &name) {
  const std::string prefix = "CRUST_PROJECT_";
  return name.size() > prefix.size() + 2 && name.compare(0, prefix.size(), prefix) == 0 &&
         name.compare(name.size() - 2, 2, "_H") == 0 &&
         name.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") == std::string::npos &&
         name.find("__") == std::string::npos;
}

// Backslashes and trigraphs are excluded before this scan. Keep track of
// multiline comments so an include-shaped line inside a comment cannot add a
// phantom header to the inventory or discharge a guard's closing directive.
void updateComment(const std::string &line, bool &inComment) {
  char quote = 0;
  for (std::size_t i = 0; i < line.size(); ++i) {
    const char here = line[i];
    const char next = i + 1 < line.size() ? line[i + 1] : 0;
    if (inComment) {
      if (here == '*' && next == '/') {
        inComment = false;
        ++i;
      }
    } else if (quote) {
      if (here == quote) quote = 0;
    } else if (here == '"' || here == '\'') {
      quote = here;
    } else if (here == '/' && next == '/') {
      return;
    } else if (here == '/' && next == '*') {
      inComment = true;
      ++i;
    }
  }
}

struct Snapshot {
  const std::filesystem::path &directory;
  std::map<std::string, std::string> &headers;
  std::string &reason;
  std::size_t remaining = 1024 * 1024;
  std::set<std::string> active;
  std::set<std::string> guarded;
  std::set<std::string> guardNames;
  bool publicChecked = false;
  const std::string &publicHeader;

  Snapshot(const std::filesystem::path &dir, std::map<std::string, std::string> &files,
           std::string &error, const std::string &bundled) : directory(dir), headers(files), reason(error), publicHeader(bundled) {}

  bool fail(std::string message) {
    reason = std::move(message);
    return false;
  }

  bool include(const std::string &name) {
    if (name.size() < 3 || name.find('.') != name.size() - 2 ||
        name.substr(name.size() - 2) != ".h" ||
        name.find_first_not_of("abcdefghijklmnopqrstuvwxyz0123456789_.") != std::string::npos)
      return fail("expected a lowercase sibling header basename");
    if (active.count(name)) return fail("recursive project include " + name);
    if (guarded.count(name) || (name == "crust.h" && publicChecked)) return true;
    if (headers.count(name)) return fail("repeated unguarded project include " + name);
    const auto path = directory / name;
    std::error_code ec;
    const auto status = std::filesystem::symlink_status(path, ec);
    if (name == "crust.h" && status.type() == std::filesystem::file_type::not_found) {
      publicChecked = true;
      return true;
    }
    if (ec || !std::filesystem::is_regular_file(status))
      return fail("expected regular sibling header " + name);
    const auto bytes = std::filesystem::file_size(path, ec);
    if (ec || bytes > remaining || (name != "crust.h" && headers.size() >= 32))
      return fail("header snapshot budget exceeded");
    std::ifstream input(path, std::ios::binary);
    std::string content(static_cast<std::size_t>(bytes), '\0');
    if (!input.read(content.data(), static_cast<std::streamsize>(bytes)) ||
        input.peek() != std::char_traits<char>::eof() || input.bad())
      return fail("could not snapshot " + name);
    if (name == "crust.h") {
      if (content != publicHeader) return fail("local crust.h differs from bundled header");
      publicChecked = true;
      return true;
    }
    remaining -= static_cast<std::size_t>(bytes);
    const auto &saved = headers.emplace(name, std::move(content)).first->second;
    active.insert(name);
    if (!inspect(saved, name)) return false;
    active.erase(name);
    return true;
  }

  bool inspect(const std::string &code, const std::string &name) {
    for (const char *word : {"\\", "??", "%:", "_Pragma", "__", "CRUST_ANALYSIS"})
      if (code.find(word) != std::string::npos)
        return fail("unsupported preprocessing or implementation extension");
    std::istringstream lines(code);
    bool inComment = false;
    bool closed = false;
    std::string guard;
    unsigned number = 0;
    const std::string conditional = "#ifndef ";
    const std::string prefix = "#include \"";
    for (std::string line; std::getline(lines, line);) {
      ++number;
      if (!line.empty() && line.back() == '\r') line.pop_back();
      if (line.find('\r') != std::string::npos) return fail("unsupported carriage return");
      if (closed) {
        if (!line.empty()) return fail("content after project header guard");
        continue;
      }
      if (!name.empty() && number == 1 && line.compare(0, conditional.size(), conditional) == 0) {
        guard = line.substr(conditional.size());
        if (!guardName(guard) || !guardNames.insert(guard).second)
          return fail("invalid or duplicate project header guard");
        continue;
      }
      if (!guard.empty() && number == 2) {
        if (line != "#define " + guard) return fail("missing matching project guard definition");
        continue;
      }
      if (line.find('#') == std::string::npos) {
        updateComment(line, inComment);
        continue;
      }
      if (inComment) return fail("directive-shaped text in multiline comment");
      if (!guard.empty() && line == "#endif") {
        closed = true;
        continue;
      }
      if (line.compare(0, prefix.size(), prefix) || line.size() <= prefix.size() + 1 ||
          line.back() != '"') return fail("unsupported preprocessing directive");
      if (!include(line.substr(prefix.size(), line.size() - prefix.size() - 1))) return false;
    }
    if (!guard.empty()) {
      if (!closed) return fail("unterminated project header guard");
      guarded.insert(name);
    }
    return true;
  }
};
}

bool collectHeaders(const std::filesystem::path &directory, const std::string &source,
                    std::map<std::string, std::string> &headers, std::string &reason, const std::string &publicHeader) {
  Snapshot snapshot(directory, headers, reason, publicHeader);
  return snapshot.inspect(source, {});
}
