#pragma once
namespace crust::frontend {
// `crust verify` and `crust compose`: the native configured verification route (N2).
int runNativeRoute(int argc, char **argv);
// `crust classify-premises FILE`: the M1 callee-premise classification alone (qualification).
int classifyPremisesCommand(int argc, char **argv);
int combineCommand(int argc, char **argv);  // increment D (combine.cpp)
}
