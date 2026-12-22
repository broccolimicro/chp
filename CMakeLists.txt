# This module is included by the Bok root build.
set(sources
    chp/analysis.cpp
    chp/graph.cpp
    chp/simulator.cpp
    chp/state.cpp
    chp/synthesize.cpp
)
add_library(bok_chp STATIC ${sources})
target_include_directories(bok_chp PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(bok_chp PUBLIC bok_petri bok_flow bok_arithmetic bok_interpret_arithmetic bok_interpret_chp bok_parse_dot bok_parse_cog bok_parse_expression bok_parse_bok bok_parse_verilog bok_parse bok_common)

if(BUILD_TESTING)
    file(GLOB fixtures CONFIGURE_DEPENDS "tests/src/*.cog")
    foreach(fixture IN LISTS fixtures)
        get_filename_component(fixture_name "${fixture}" NAME)
        configure_file("${fixture}" "${CMAKE_CURRENT_BINARY_DIR}/tests/src/${fixture_name}" COPYONLY)
    endforeach()
    set(test_sources
        tests/dot.cpp
        tests/helpers.cpp
        tests/test_cog_to_flow.cpp
        tests/test_flatten.cpp
    )
    if(test_sources)
        add_executable(bok_chp_test ${test_sources})
        target_include_directories(bok_chp_test PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/tests")
        target_link_libraries(bok_chp_test PRIVATE bok_chp bok_interpret_chp bok_interpret_flow bok_interpret_verilog bok_interpret_arithmetic bok_parse_cog bok_parse_chp bok_parse_dot bok_parse_verilog bok_petri bok_flow bok_verilog bok_arithmetic bok_parse_expression bok_parse_bok bok_parse bok_common GTest::gtest_main)
        add_test(NAME chp COMMAND bok_chp_test)
    endif()
endif()
