cmake_minimum_required(VERSION 3.20)
project(CRust LANGUAGES C CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
include(CTest)
option(CRUST_FRONTEND "Build Clang C frontend" ON)
option(CRUST_PRODUCTION_QUALIFICATION "Build specialized production evidence engines and fixtures" OFF)
option(CRUST_EXTERNAL_CONTRACT_TESTS "Run independent application adoption fixtures"
  ${CRUST_PRODUCTION_QUALIFICATION})
option(CRUST_SANITIZE "Instrument project targets with ASan and UBSan" OFF)
if(CRUST_SANITIZE)
  add_compile_options(-fsanitize=address,undefined -fno-omit-frame-pointer)
  add_link_options(-fsanitize=address,undefined)
endif()
add_subdirectory(src/kernel)
add_subdirectory(src/package)
if(CRUST_FRONTEND)
  add_subdirectory(src/correspondence)
  add_subdirectory(src/frontend)
  add_subdirectory(src/admission)
  add_subdirectory(src/contracts)
  if(CRUST_PRODUCTION_QUALIFICATION)
    add_subdirectory(src/production)
  endif()
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME coverage COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/ci/coverage.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME adversarial COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/review/review.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME construction-paths COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/construction_paths.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/examples/partial_cleanup.c)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME immutable-dispatch COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/dispatch.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/tests/frontend/deep.c)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME embedded-header-rebuild COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/embed_dependency.py ${CMAKE_COMMAND})
endif()

if(BUILD_TESTING AND CRUST_FRONTEND AND CRUST_EXTERNAL_CONTRACT_TESTS)
  add_subdirectory(tests/g1)
  add_subdirectory(tests/g2)
endif()

if(BUILD_TESTING AND CRUST_FRONTEND)
  add_subdirectory(tests/g3)
endif()

if(BUILD_TESTING)
  add_executable(annotation_erasure tests/frontend/erasure.c)
  set_target_properties(annotation_erasure PROPERTIES C_STANDARD 11 C_EXTENSIONS OFF)
  target_include_directories(annotation_erasure PRIVATE include)
  add_test(NAME annotation-erasure COMMAND annotation_erasure)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME contracts-evidence-mode COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/evidence.py ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts)
  add_test(NAME independent-annotation-review COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/adversarial/annotation_review.py $<TARGET_FILE:crust> --cc ${CMAKE_C_COMPILER})
  add_test(NAME lifetime-source COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/from.py $<TARGET_FILE:crust>)
endif()
