CXX      := /opt/homebrew/opt/llvm/bin/clang++
CXXFLAGS := -std=c++20 -O3 -mcpu=native -Wall -Wextra -Wno-unused-function -I.
GMP_INC  := -I/opt/homebrew/opt/gmp/include
GMP_LIB  := -L/opt/homebrew/opt/gmp/lib -Wl,-rpath,/opt/homebrew/opt/gmp/lib -lgmp

COMMON_HDRS := common/mont128.hpp common/ntt_poly.hpp common/factor_common.hpp common/qform.hpp common/u256_mont.hpp common/subexp_stores.hpp

all: engine1_door_c engine2_subexp engine3_cl_bsgs tests_unit

engine1_door_c: engine1_door_c.cpp $(COMMON_HDRS)
	$(CXX) $(CXXFLAGS) $< -o $@

engine2_subexp: engine2_subexp.cpp $(COMMON_HDRS)
	$(CXX) $(CXXFLAGS) $(GMP_INC) $< $(GMP_LIB) -pthread -o $@

engine3_cl_bsgs: engine3_cl_bsgs.cpp $(COMMON_HDRS)
	$(CXX) $(CXXFLAGS) $(GMP_INC) $< $(GMP_LIB) -o $@

tests_unit: tests_unit.cpp $(COMMON_HDRS)
	$(CXX) $(CXXFLAGS) $(GMP_INC) $< $(GMP_LIB) -pthread -o $@

clean:
	rm -f engine1_door_c engine2_subexp engine3_cl_bsgs tests_unit

.PHONY: all clean
