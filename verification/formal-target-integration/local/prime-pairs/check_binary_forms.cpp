// Independent arithmetic check of the degree-24 labels on the finite scan.
// No cubic exponentiation, corner orientations or residue lookup tables.
// For A = 1, 2 generate all integer values of the two forms
// A x^2 + xy + (6/A)y^2 with discriminant -23 on n = 1 mod 12.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using i64 = std::int64_t;
constexpr int limit = 254803968;
constexpr int first = 1 << 18;
constexpr int size12 = limit / 12 + 1;

template<int A>
void represent(std::vector<unsigned char>& mask) {
    // 4A n = u^2 + 23 y^2, u = 2A x + y. Simultaneous negation
    // allows y >= 0. Trying both signs of u covers all x.
    for (i64 y = 0; 23*y*y <= 4LL*A*limit; ++y) {
        const i64 c = 23*y*y;
        for (i64 u = y % 2; u*u + c <= 4LL*A*limit; u += 2) {
            if ((u-y) % (2*A) && (u+y) % (2*A)) continue;
            const i64 total = u*u + c;
            if (total % (48*A) != 4*A) continue;
            const int n = static_cast<int>(total / (4*A));
            mask[n / 12] |= A;
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("Pass the complete scan TSV");
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("Cannot read scan");
    std::vector<signed char> recorded(size12, 0);
    int rows = 0, last = 0, end = 0;
    std::string line;
    while (std::getline(input, line)) {
        if (!line.compare(0, 4, "end\t")) {
            std::istringstream row(line.substr(4));
            if (!(row >> end) || end != limit) throw std::runtime_error("Wrong scan cutoff");
        }
        if (line.compare(0, 6, "field\t")) continue;
        std::istringstream row(line.substr(6));
        int p, v;
        if (!(row >> p >> v) || p <= last || p < first || p > limit ||
            p % 12 != 1 || (v != -16 && v != 8)) throw std::runtime_error("Invalid field row");
        recorded[p / 12] = static_cast<signed char>(v);
        last = p;
        ++rows;
    }
    if (end != limit || rows != 1737381) throw std::runtime_error("Incomplete scan");
    std::vector<unsigned char> mask(size12, 0);
    represent<1>(mask);
    represent<2>(mask);

    // Sieve just 12k+1. For each possible prime divisor d >= 5 coprime
    // to 6, find the first multiple at least d^2 in the progression.
    std::vector<bool> composite(size12, false);
    for (int d = 5; d <= limit/d; d += 2) {
        if (d % 3 == 0) continue;
        int v = d*d; // d^2 is already 1 modulo 12.
        for (; v <= limit; v += 12*d) composite[v / 12] = true;
    }
    std::array<int,3> counts{};
    int residual = 0;
    for (int k = 1; k < size12; ++k) {
        const int p = 12*k + 1;
        if (p < first || p > limit) continue;
        if (composite[k]) {
            if (recorded[k]) throw std::runtime_error("Composite labeled prime");
            continue;
        }
        const auto kind = mask[k];
        if (kind > 2) throw std::runtime_error("Prime represented by both forms");
        ++counts[kind];
        const int expected = kind == 1 ? -16 : (kind == 2 ? 8 : 0);
        if (recorded[k] != expected) {
            if (residual < 6) std::cerr << p << " form " << expected
                                        << " cubic " << int(recorded[k]) << '\n';
            ++residual;
        }
    }
    std::cout << "DISCRIMINANT_MINUS_23 neither=" << counts[0]
              << " principal=" << counts[1] << " second=" << counts[2]
              << " mismatches=" << residual << '\n';
    return residual == 0 ? 0 : 1;
}
