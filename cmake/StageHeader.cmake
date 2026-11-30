# Always compare bytes; make implementations may compare timestamps in seconds.
# Stage in the destination directory, then atomically replace the visible file.
function(crust_stage_header target input directory)
  add_custom_target(${target}_annotation_header
    COMMAND "${CMAKE_COMMAND}" "-DINPUT=${input}" "-DDEST=${directory}/crust.h"
            -P "${CMAKE_CURRENT_FUNCTION_LIST_FILE}"
    BYPRODUCTS "${directory}/crust.h"
    VERBATIM)
  add_dependencies(${target} ${target}_annotation_header)
endfunction()

if(DEFINED INPUT AND DEFINED DEST)
  file(SHA256 "${INPUT}" wanted)
  if(EXISTS "${DEST}")
    file(SHA256 "${DEST}" actual)
    if(actual STREQUAL wanted)
      return()
    endif()
  endif()
  configure_file("${INPUT}" "${DEST}.staging" COPYONLY)
  file(RENAME "${DEST}.staging" "${DEST}")
endif()
