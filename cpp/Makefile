CXX := g++
CXXFLAGS := -O3 -march=native -std=c++17 -fopenmp -Wall -Wextra

.PHONY: all clean

all: verifier optimizer

verifier: verifier.cpp
	$(CXX) $(CXXFLAGS) -o verifier verifier.cpp

optimizer: optimizer.cpp
	$(CXX) $(CXXFLAGS) -o optimizer optimizer.cpp

clean:
	rm -f verifier optimizer
