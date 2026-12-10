// Scan the complete ascending prime prefix, retaining late motion and field-score inputs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using Cubic = std::array<u64, 3>;

Cubic square(const Cubic &a, u64 p) {
    auto [x, y, z] = a;
    u64 c0 = x*x, c1 = 2*x*y, c2 = y*y + 2*x*z, c3 = 2*y*z, c4 = z*z;
    return {(c0+c3)%p, (c1+c3+c4)%p, (c2+c4)%p};
}

Cubic frobenius(u64 p) {
    // Square, then multiply by the indeterminate where a bit of p is 1.
    Cubic result{1, 0, 0};
    u64 bit = 1;
    while (bit <= p/2) bit <<= 1;
    for (; bit; bit >>= 1) {
        result = square(result, p);
        if (p & bit) {
            auto [x, y, z] = result;
            result = {z, (x+z)%p, y};
        }
    }
    return result;
}

char prime_action(u64 p, const std::array<bool, 23> &quadratic_residues) {
    if (p == 23) return 'r';
    // Quadratic reciprocity for discriminant -23. A nonsquare gives a swap.
    if (!quadratic_residues[p%23]) return 's';
    Cubic b = frobenius(p);
    if (b == Cubic{0, 1, 0}) return 'f';

    // For conjugates a=t, b=t^p, c=t^(p^2), the archive uses
    // (a-b)(b-c)(c-a) = Tr(t*b^2) - Tr(t^2*b).
    // The traces of 1, t, t^2 are 3, 0, 2.
    Cubic b2 = square(b, p);
    u64 delta = ((3*b2[2]+2*b2[1]) + 7*p - (3*b[1]+2*(b[0]+b[2])))%p;
    if ((delta*delta + 23)%p != 0) {
        throw std::runtime_error("Incorrect cubic discriminant at " + std::to_string(p));
    }
    return 2*delta <= p ? '+' : '-';
}

int move_corner(int slot, char action) {
    if (action == '+') return (slot+1)%3;
    if (action == '-') return (slot+2)%3;
    if (action == 's' && slot != 0) return 3-slot;
    return slot;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "Usage: scan_late_cylinder <maximum-cutoff> <output.tsv>\n";
        return 2;
    }
    u64 limit = std::stoull(argv[1]);
    if (limit < 121 || limit > (u64{1} << 29)) {
        std::cerr << "Cutoff outside [121, 2^29]\n";
        return 2;
    }
    std::ofstream output(argv[2]);
    if (!output) throw std::runtime_error("Cannot open scan output");
    std::vector<bool> composite(limit/2 + 1);
    for (u64 p = 3; p <= limit/p; p += 2) {
        if (!composite[p/2]) {
            for (u64 n = p*p; n <= limit; n += 2*p) composite[n/2] = true;
        }
    }
    std::array<bool, 23> residues{};
    for (int v = 1; v < 23; ++v) residues[(v*v)%23] = true;
    constexpr u64 scan_width = 16384;
    constexpr u64 guard = 512;
    constexpr u64 field_floor = u64{1} << 18;
    u64 prime_count = 0;
    std::array<int, 3> slots{0, 1, 2};
    for (u64 p = 2; p <= limit; p += p == 2 ? 1 : 2) {
        if (p != 2 && composite[p/2]) continue;
        const char action = prime_action(p, residues);
        ++prime_count;
        const bool retain = p <= 641 ||
            ((u64{1} << 25)-guard <= p && p <= (u64{1} << 25)+scan_width+guard) ||
            ((u64{1} << 26)-guard <= p && p <= (u64{1} << 26)+scan_width+guard) ||
            ((u64{1} << 27)-guard <= p && p <= (u64{1} << 27)+scan_width+guard) ||
            (240000000-guard <= p && p <= 240000000+scan_width+guard);
        if (retain) {
            output << "motion\t" << p << '\t' << action << '\t'
                   << slots[0] << slots[1] << slots[2] << '\n';
        }
        if (p >= field_floor && p%12 == 1) {
            if (action == 'f') output << "field\t" << p << "\t-16\n";
            if (action == '+' || action == '-') output << "field\t" << p << "\t8\n";
        }
        for (int &slot : slots) slot = move_corner(slot, action);
    }
    output << "end\t" << limit << '\t' << prime_count << '\t' << slots[0] << slots[1] << slots[2] << '\n';
    if (!output) throw std::runtime_error("Failed to write complete scan");
}
