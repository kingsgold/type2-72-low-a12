// Cold only: direct 60-bit Gray code, no projection tables or cost capping.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

int main() {
    using Row = std::uint64_t;
    unsigned id;
    while (std::cin >> id) {
        std::array<Row,24> basis{};
        std::array<Row,60> pivot{};
        for (auto &r : basis) {
            if (!(std::cin >> r) || (r >> 60)) return 2;
            for (int k=0;k<60;k+=5) if (std::popcount((r >> k) & 31U) % 2) return 3;
            Row t=r;
            while (t && pivot[std::countr_zero(t)]) t ^= pivot[std::countr_zero(t)];
            if (!t) return 4;
            pivot[std::countr_zero(t)]=t;
        }
        std::array<unsigned,61> count{};
        Row word=0;
        ++count[0];
        for (unsigned i=1;i<(1u<<24);++i) {
            word ^= basis[std::countr_zero(i)];
            ++count[std::popcount(word)];
        }
        for (unsigned j=1;j<=60;++j) if (j%4 && count[j]) return 5;
        if (count[0]!=1 || count[60] || count[4] || count[8]) return 6;
        std::cout << id;
        for (unsigned j: {12,48,52,56}) std::cout << ' ' << count[j];
        std::cout << '\n';
    }
    return std::cin.eof() ? 0 : 1;
}
