find_package(Python3 REQUIRED COMPONENTS Interpreter)
add_test(NAME compilation-database COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/database.py $<TARGET_FILE:crust> ${LLVM_TOOLS_BINARY_DIR}/clang
  ${PROJECT_SOURCE_DIR})
