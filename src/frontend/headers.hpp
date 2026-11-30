#pragma once
#include <filesystem>
#include <map>
#include <string>

// Snapshot a bounded tree of sibling project headers. Clang still performs
// preprocessing on the original bytes inside the in-memory filesystem.
bool collectHeaders(const std::filesystem::path &directory, const std::string &source,
                    std::map<std::string,std::string> &headers, std::string &reason, const std::string &publicHeader);
