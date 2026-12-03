# Distributions can ship either a monolithic LLVM target or component libraries.
# Link the components used directly by our clients through LLVM's package exports.
if(TARGET LLVM)
  set(crust_llvm_runtime LLVM)
else()
  llvm_map_components_to_libnames(crust_llvm_runtime Support Option)
endif()

# LLVM release builds commonly disable RTTI (LLVM_ENABLE_RTTI OFF). Code that
# instantiates LLVM's polymorphic templates must then also be compiled without
# RTTI, or its typeinfo objects refer to base-class typeinfo that the LLVM
# libraries do not define. Distributions built with RTTI need no change.
set(crust_llvm_compile_options)
if(NOT LLVM_ENABLE_RTTI)
  list(APPEND crust_llvm_compile_options -fno-rtti)
endif()

# Clang plugins (MODULE targets loaded with -fplugin) must use the host clang's
# own copy of Clang and LLVM. When clang links the shared libclang-cpp, the
# plugin links the same shared libraries. A statically linked clang (as in the
# LLVM release archives) exports its symbols for plugins instead; linking a
# second copy into the plugin would put duplicate LLVM global state in one
# process.
if(CLANG_LINK_CLANG_DYLIB)
  set(crust_clang_plugin_libraries clang-cpp ${crust_llvm_runtime})
elseif(LLVM_ENABLE_PLUGINS)
  set(crust_clang_plugin_libraries)
else()
  message(FATAL_ERROR "this LLVM neither shares libclang-cpp with clang nor supports clang plugins")
endif()
