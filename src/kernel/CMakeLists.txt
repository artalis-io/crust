add_library(crust_kernel kernel.cpp reader.cpp scalar_cfg.cpp)
target_include_directories(crust_kernel PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
target_compile_features(crust_kernel PUBLIC cxx_std_17)
target_compile_options(crust_kernel PRIVATE -Wall -Wextra -Wpedantic -Werror)
if(BUILD_TESTING)
  add_executable(crust_kernel_test ../../tests/kernel/kernel_test.cpp)
  target_link_libraries(crust_kernel_test PRIVATE crust_kernel)
  add_test(NAME kernel COMMAND crust_kernel_test)
endif()
add_executable(crust-ir driver.cpp)
target_link_libraries(crust-ir PRIVATE crust_kernel)
# M1.2 qualification only: the kernel driver with one selectable fault in the nullable direct application
# (CRUST_FAULT_NULLABLE); the product kernel and driver above are built without it.
add_library(crust_kernel_fault STATIC kernel.cpp reader.cpp scalar_cfg.cpp)
target_include_directories(crust_kernel_fault PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
target_compile_features(crust_kernel_fault PUBLIC cxx_std_17)
target_compile_options(crust_kernel_fault PRIVATE -Wall -Wextra -Wpedantic -Werror)
target_compile_definitions(crust_kernel_fault PRIVATE CRUST_FAULT_INJECTION=1)
add_executable(crust-ir-fault driver.cpp)
target_link_libraries(crust-ir-fault PRIVATE crust_kernel_fault)
if(BUILD_TESTING)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME local-aggregate-inventory COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/owned_children/local_inventory.py --kernel $<TARGET_FILE:crust-ir>)
  add_test(NAME projected-allocation-wire COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/owned_children/projected_wire.py $<TARGET_FILE:crust-ir>)
  add_test(NAME allocator-instance-graphs COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/allocator_instances/probes.py $<TARGET_FILE:crust-ir>)
  add_test(NAME concrete-ir COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/kernel/concrete.py $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME independent-kernel-review COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/../../tests/adversarial/kernel_review.py $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_executable(crust_region_test ../../tests/kernel/region_test.cpp)
  target_link_libraries(crust_region_test PRIVATE crust_kernel)
  add_test(NAME regions COMMAND crust_region_test)
endif()
if(BUILD_TESTING)
  add_test(NAME resource-mutation-cfg COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/differential/resource_mutation.py --kernel $<TARGET_FILE:crust-ir>)
  add_test(NAME aggregate-return-cfg COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/kernel/aggregate.py $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME nested-loans COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/differential/reborrows.py --kernel $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME initialized-storage-boundaries COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/adversarial/initialized_storage.py $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME conditional-byte-resize COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/kernel/conditional.py --kernel $<TARGET_FILE:crust-ir>)
  add_test(NAME initialized-storage-cfg COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/differential/initialization.py --kernel $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME local-call-outcomes COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/local_calls/qualification.py --kernel $<TARGET_FILE:crust-ir>)
endif()
