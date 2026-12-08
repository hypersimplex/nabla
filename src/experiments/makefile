CXX := clang++
CXXFLAGS := -std=c++23 -Wall -Wextra -Werror -g -fno-omit-frame-pointer
SRCS := gc_half_space_copying.cpp test_gc_half_space_copying.cpp

.PHONY: all test asan msan clean

all:
	$(CXX) $(CXXFLAGS) -O0 $(SRCS) -o test_gc_half_space_copying.o

test: all
	./test_gc_half_space_copying.o

asan:
	$(CXX) $(CXXFLAGS) -O1 -fsanitize=address,leak,undefined $(SRCS) -o test_gc_asan.o
	ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=1:strict_string_checks=1 ./test_gc_asan.o

msan:
	$(CXX) $(CXXFLAGS) -O1 -fsanitize=memory -fsanitize-memory-track-origins $(SRCS) -o test_gc_msan.o
	./test_gc_msan.o

clean:
	rm -f test_gc_half_space_copying.o test_gc_asan.o test_gc_msan.o
