find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
# Native configured route (N2): the in-process compiler's identity is bound to the
# exact libraries and builtin headers of the LLVM installation it was built with.
get_target_property(_crust_clang_cpp clang-cpp LOCATION)
if(TARGET LLVM)
  get_target_property(_crust_llvm_library LLVM LOCATION)
else()
  set(_crust_llvm_library "")
endif()
set(_crust_resource_dir "${LLVM_LIBRARY_DIR}/clang/${LLVM_VERSION_MAJOR}")
file(SHA256 "${_crust_clang_cpp}" _crust_clang_cpp_sha256)
if(_crust_llvm_library)
  file(SHA256 "${_crust_llvm_library}" _crust_llvm_sha256)
else()
  # No shared LLVM (component archives, as in the LLVM release archives for Linux):
  # LLVM is linked statically into this executable.
  set(_crust_llvm_sha256 "static")
endif()
file(GLOB_RECURSE _crust_builtin_headers RELATIVE "${_crust_resource_dir}/include" "${_crust_resource_dir}/include/*")
list(SORT _crust_builtin_headers)
set(_crust_builtin_listing "")
foreach(_header IN LISTS _crust_builtin_headers)
  file(SHA256 "${_crust_resource_dir}/include/${_header}" _digest)
  string(APPEND _crust_builtin_listing "${_header}:${_digest}\n")
endforeach()
string(SHA256 _crust_builtin_sha256 "${_crust_builtin_listing}")
include(${PROJECT_SOURCE_DIR}/cmake/StageHeader.cmake)
include(${PROJECT_SOURCE_DIR}/cmake/LLVMRuntime.cmake)
# The native configured route's executable. `crust` is the product. `crust-fault` is
# for qualification only: a hook can omit recording one verification phase, for the
# controls showing that native_verified then cannot be issued.
function(crust_native_route_executable name)
  add_executable(${name} frontend.cpp database.cpp headers.cpp native_route.cpp combine.cpp l0.cpp l1.cpp components.cpp growth.cpp)
  target_compile_definitions(${name} PRIVATE
    CRUST_CLANG_RESOURCE_DIR="${_crust_resource_dir}"
    CRUST_EXPECTED_CLANG_CPP_SHA256="${_crust_clang_cpp_sha256}"
    CRUST_EXPECTED_LLVM_SHA256="${_crust_llvm_sha256}"
    CRUST_EXPECTED_BUILTIN_SHA256="${_crust_builtin_sha256}"
    CRUST_BUILD_PROVENANCE="${CMAKE_CXX_COMPILER_ID} ${CMAKE_CXX_COMPILER_VERSION}, LLVM_DIR=${LLVM_DIR}"
    CRUST_CLANG_DRIVER="${LLVM_TOOLS_BINARY_DIR}/clang")
  if(name STREQUAL "crust")
    crust_stage_header(${name} "${PROJECT_SOURCE_DIR}/include/crust.h" "${CMAKE_CURRENT_BINARY_DIR}")
  else()
    add_dependencies(${name} crust_annotation_header)  # one staging rule for the shared header
  endif()
  target_compile_features(${name} PRIVATE cxx_std_17)
  target_compile_options(${name} PRIVATE -Wall -Wextra -Wpedantic -Werror ${crust_llvm_compile_options})
  target_include_directories(${name} SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
  target_include_directories(${name} PRIVATE ${CMAKE_CURRENT_BINARY_DIR})
  target_link_libraries(${name} PRIVATE crust_kernel crust_correspondence clang-cpp ${crust_llvm_runtime})
endfunction()
crust_native_route_executable(crust)
crust_native_route_executable(crust-fault)
target_compile_definitions(crust-fault PRIVATE CRUST_FAULT_INJECTION=1)
if(BUILD_TESTING)
  add_subdirectory(../../tests/database ${CMAKE_CURRENT_BINARY_DIR}/database-tests)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME frontend COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/check.py $<TARGET_FILE:crust>
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/lifecycle.c)
  add_test(NAME allocator-frontend COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/allocator.py $<TARGET_FILE:crust>
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/allocator.c)
  add_test(NAME field-adversarial COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/adversarial/field_review.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING)
  add_test(NAME deep-destructor COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/deep.py $<TARGET_FILE:crust>
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/frontend/deep.c)
endif()
if(BUILD_TESTING)
  add_test(NAME owned-field COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/field.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/examples/partial_cleanup.c)
endif()
if(BUILD_TESTING)
  add_test(NAME project-headers COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/headers.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/include/crust.h)
endif()
if(BUILD_TESTING)
  add_test(NAME borrowed-interface COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/interface.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/tests/frontend/interface.c)
endif()
if(BUILD_TESTING)
  add_test(NAME interface-adversarial COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/adversarial/interface_review.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING)
  add_test(NAME owning-interface-return COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/interface_return.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/tests/frontend/interface_return.c)
endif()
if(BUILD_TESTING)
  add_test(NAME standalone-consumption-contracts COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/standalone/qualify.py $<TARGET_FILE:crust>)
endif()
