# Distributions can ship either a monolithic LLVM target or component libraries.
# Link the components used directly by our clients through LLVM's package exports.
if(TARGET LLVM)
  set(crust_llvm_runtime LLVM)
else()
  llvm_map_components_to_libnames(crust_llvm_runtime Support Option)
endif()
