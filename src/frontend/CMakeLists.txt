find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
add_executable(crust frontend.cpp database.cpp headers.cpp)
include(${PROJECT_SOURCE_DIR}/cmake/StageHeader.cmake)
crust_stage_header(crust "${PROJECT_SOURCE_DIR}/include/crust.h" "${CMAKE_CURRENT_BINARY_DIR}")
target_compile_definitions(crust PRIVATE CRUST_CLANG_DRIVER="${LLVM_TOOLS_BINARY_DIR}/clang")
target_compile_features(crust PRIVATE cxx_std_17)
target_compile_options(crust PRIVATE -Wall -Wextra -Wpedantic -Werror)
target_include_directories(crust SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
target_include_directories(crust PRIVATE ${CMAKE_CURRENT_BINARY_DIR})
include(${PROJECT_SOURCE_DIR}/cmake/LLVMRuntime.cmake)
target_compile_options(crust PRIVATE ${crust_llvm_compile_options})
target_link_libraries(crust PRIVATE crust_kernel clang-cpp ${crust_llvm_runtime})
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
