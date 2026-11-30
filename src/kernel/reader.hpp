#pragma once
#include "kernel.hpp"
#include <iosfwd>

namespace crust {
Result parse(std::istream &, Program &);
}
