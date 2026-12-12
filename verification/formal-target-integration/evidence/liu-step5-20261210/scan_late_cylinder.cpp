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

void descending_seeds(u64 limit, const std::vector<bool> &composite,
                      const std::array<bool, 23> &residues, std::vector<u64> cuts) {
    std::sort(cuts.rbegin(), cuts.rend());
    cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
    if (cuts.front() > limit) throw std::runtime_error("Seed cutoff exceeds scan limit");
    std::array<int, 3> descending{0, 1, 2};
    std::array<int, 3> ascending{0, 1, 2};
    u64 prime_count = 0;
    auto next = cuts.begin();
    auto report_through = [&](u64 p) {
        while (next != cuts.end() && *next >= p) {
            std::cout << "seed\t" << *next++ << '\t'
                      << descending[0] << descending[1] << descending[2] << '\n';
        }
    };
    auto visit = [&](u64 p) {
        report_through(p);
        const char action = prime_action(p, residues);
        ++prime_count;
        for (int &slot : descending) slot = move_corner(slot, action);
        // A reversed visit prepends this action to the ascending path.
        const auto later = ascending;
        for (int slot = 0; slot < 3; ++slot) ascending[slot] = later[move_corner(slot, action)];
    };
    for (u64 p = (limit % 2 == 0 ? limit - 1 : limit); p >= 3; p -= 2) {
        if (!composite[p/2]) visit(p);
    }
    visit(2);
    report_through(0);
    std::cout << "end\t" << limit << '\t' << prime_count << '\t'
              << ascending[0] << ascending[1] << ascending[2] << '\t'
              << descending[0] << descending[1] << descending[2] << '\n';
}

int main(int argc, char **argv) {
    const bool reverse = argc >= 2 && std::string(argv[1]) == "--descending-seeds";
    if ((!reverse && argc != 3 && argc != 4) || (reverse && argc < 4)) {
        std::cerr << "Usage: scan_late_cylinder <maximum-cutoff> <output.tsv> [field-orientations.tsv]\n"
                  << "   or: scan_late_cylinder --descending-seeds <maximum-cutoff> <seed-cutoff> ...\n";
        return 2;
    }
    const u64 limit = std::stoull(argv[reverse ? 2 : 1]);
    if (limit < (reverse ? 2 : 121) || limit > (u64{1} << 29)) {
        std::cerr << (reverse ? "Cutoff outside [2, 2^29]\n" : "Cutoff outside [121, 2^29]\n");
        return 2;
    }
    std::ofstream output;
    std::ofstream orientations;
    if (!reverse) {
        if (argc == 4) {
            if (std::string(argv[2]) == argv[3]) throw std::runtime_error("Use separate output paths");
            orientations.open(argv[3]);
            if (!orientations) throw std::runtime_error("Cannot open field orientation output");
        }
        output.open(argv[2]);
        if (!output) throw std::runtime_error("Cannot open scan output");
    }
    std::vector<bool> composite(limit/2 + 1);
    for (u64 p = 3; p <= limit/p; p += 2) {
        if (!composite[p/2]) {
            for (u64 n = p*p; n <= limit; n += 2*p) composite[n/2] = true;
        }
    }
    std::array<bool, 23> residues{};
    for (int v = 1; v < 23; ++v) residues[(v*v)%23] = true;
    if (reverse) {
        std::vector<u64> cuts;
        for (int k = 3; k < argc; ++k) cuts.push_back(std::stoull(argv[k]));
        descending_seeds(limit, composite, residues, cuts);
        return 0;
    }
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
            if (orientations.is_open() && (action == 'f' || action == '+' || action == '-')) {
                orientations << p << '\t' << action << '\n';
            }
            if (action == 'f') output << "field\t" << p << "\t-16\n";
            if (action == '+' || action == '-') output << "field\t" << p << "\t8\n";
        }
        for (int &slot : slots) slot = move_corner(slot, action);
    }
    output << "end\t" << limit << '\t' << prime_count << '\t' << slots[0] << slots[1] << slots[2] << '\n';
    if (!output) throw std::runtime_error("Failed to write complete scan");
    if (orientations.is_open()) {
        orientations.close();
        if (!orientations) throw std::runtime_error("Failed to write field orientations");
    }
}
