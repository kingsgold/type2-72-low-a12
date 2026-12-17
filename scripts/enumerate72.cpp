// Standalone, fixed-size binary [72,36] audit. Only input: plain text on stdin.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
constexpr int K = 36;
constexpr int N = 2 * K;
using Rows = std::array<U, K>;
using Points = std::array<int, K>;

void check(bool good, const char *why) {
    if (!good) throw std::runtime_error(why);
}

std::string binary(int n) {
    std::string s;
    check(bool(std::cin >> s) && int(s.size()) == n && s.find_first_not_of("01") == std::string::npos,
          "bad input row");
    return s;
}

// Return the right block after reducing [left | right] to [I | B].
Rows systematic(Rows left, Rows right) {
    for (int i = 0; i < K; ++i) {
        U bit = U{1} << i;
        int p = i;
        while (p < K && !(left[p] & bit)) ++p;
        check(p < K, "singular information set");
        std::swap(left[p], left[i]);
        std::swap(right[p], right[i]);
        for (int j = 0; j < K; ++j) {
            if (j != i && (left[j] & bit)) {
                left[j] ^= left[i];
                right[j] ^= right[i];
            }
        }
    }
    for (int i = 0; i < K; ++i) check(left[i] == (U{1} << i), "failed elimination");
    return right;
}

struct Search {
    int side;
    const Points &info, &other;
    Rows block;
    std::array<U, 7> visits{};

    // One node per strictly increasing nonempty subset of size <= 6.
    template<int depth> void extend(int first, U mask, U image) {
        for (int j = first; j < K; ++j) {
            const U u = mask | (U{1} << j);
            const U v = image ^ block[j];
            ++visits[depth];
            if (depth + std::popcount(v) <= 12) {
                std::string word(N, '0');
                for (int k = 0; k < K; ++k) {
                    word[info[k]] = char('0' + ((u >> k) & 1));
                    word[other[k]] = char('0' + ((v >> k) & 1));
                }
                std::cout << "H " << side << ' ' << word << '\n';
            }
            // A heavy prefix must NOT prune an extension; XOR can cancel bits.
            if constexpr (depth < 6) extend<depth + 1>(j + 1, u, v);
        }
    }

    void run() {
        extend<1>(0, 0, 0);
        std::cout << "V " << side;
        for (int j = 1; j <= 6; ++j) std::cout << ' ' << visits[j];
        std::cout << '\n';
    }
};

void low_words() {
    std::array<Points, 2> points{};
    std::array<bool, N> used{};
    for (auto &half : points) {
        for (int &x : half) {
            check(bool(std::cin >> x) && x >= 0 && x < N && !used[x], "not a partition");
            used[x] = true;
        }
    }
    std::array<Rows, 2> g{};
    for (int i = 0; i < K; ++i) {
        std::string s = binary(N);
        for (int a = 0; a < 2; ++a)
            for (int j = 0; j < K; ++j)
                g[a][i] |= U(s[points[a][j]] - '0') << j;
        check((std::popcount(g[0][i]) + std::popcount(g[1][i])) % 4 == 0, "row mod 4");
        for (int j = 0; j <= i; ++j) {
            int t = std::popcount(g[0][i] & g[0][j]) + std::popcount(g[1][i] & g[1][j]);
            check(t % 2 == 0, "nonzero Gram entry");
        }
    }
    const Rows b = systematic(g[0], g[1]);
    const Rows d = systematic(g[1], g[0]);
    for (int i = 0; i < K; ++i)
        for (int j = 0; j < K; ++j)
            check(((b[i] >> j) & 1) == ((d[j] >> i) & 1), "blocks not transposes");
    Search{0, points[0], points[1], b}.run();
    Search{1, points[1], points[0], d}.run();
}

// Distinct counting implementation: two tables of images for ALL 18-bit inputs,
// built by doubling, then Cartesian products by weight. No use of Search or
// systematic(). Its systematic rows are supplied by a Python projection solve.
using Buckets = std::array<std::vector<U>, 9>;
Buckets tabulate(const Rows &block, int offset) {
    std::vector<U> images(1 << 18);
    for (int i = 0; i < 18; ++i)
        for (int j = 0; j < (1 << i); ++j)
            images[(1 << i) + j] = images[j] ^ block[offset + i];
    Buckets b;
    for (unsigned j = 0; j < images.size(); ++j) {
        int w = std::popcount(j);
        if (w <= 8) b[w].push_back(images[j]); // keep multiplicities
    }
    return b;
}

void direct_counts() {
    for (int side = 0; side < 2; ++side) {
        Rows block{};
        for (U &r : block) {
            std::string s = binary(K);
            for (int j = 0; j < K; ++j) r |= U(s[j] - '0') << j;
        }
        const auto a = tabulate(block, 0), b = tabulate(block, 18);
        std::array<U, 17> counts{};
        U visits = 0;
        for (int t = 1; t <= 8; ++t) {
            for (int i = 0; i <= t; ++i) {
                visits += U(a[i].size()) * b[t-i].size();
                for (U x : a[i]) {
                    for (U y : b[t-i]) {
                        const int q = std::popcount(x ^ y);
                        // Side 1 owns only the words not covered on side 0.
                        if (t + q <= 16 && (side == 0 || q > 8)) ++counts[t + q];
                    }
                }
            }
        }
        std::cout << visits;
        for (int i = 1; i <= 16; ++i) std::cout << ' ' << counts[i];
        std::cout << '\n';
    }
}
} // namespace

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        check(argc == 2, "use words or count16");
        if (std::string(argv[1]) == "words") low_words();
        else if (std::string(argv[1]) == "count16") direct_counts();
        else throw std::runtime_error("unknown mode");
        std::string extra;
        check(!(std::cin >> extra), "unexpected trailing input");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "error: " << e.what() << '\n';
        return 1;
    }
}
