// Mark the products 2^a * u * v with u,v odd and u <= v < 2^(a+1)*u.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using std::int64_t;
    constexpr int64_t limit = 11'890'646'454;
    constexpr int64_t block = 1 << 20;
    std::vector<unsigned char> marked(block);
    std::array<int64_t, 15> first{};
    int64_t start = 0;
    for (int64_t lo = 1; lo <= limit; lo += block) {
        const int64_t hi = std::min(limit, lo + block - 1);
        std::fill(marked.begin(), marked.end(), 0);
        for (int64_t power = 1; power <= hi; power *= 2) {
            const int64_t lower = (lo + power - 1) / power;
            const int64_t upper = hi / power;
            for (int64_t u = 1; u * u <= upper; u += 2) {
                int64_t v = std::max(u, (lower + u - 1) / u);
                if (v % 2 == 0) ++v;
                const int64_t last = std::min(upper / u, 2 * power * u - 1);
                for (; v <= last; v += 2) marked[power * u * v - lo] = 1;
            }
        }
        for (int64_t n = lo; n <= hi; ++n) {
            if (marked[n - lo]) {
                if (start == 0) start = n;
            } else if (start != 0) {
                const int64_t length = n - start;
                if (length <= 14 && first[length] == 0) first[length] = start;
                start = 0;
            }
        }
    }
    for (int length = 1; length <= 14; ++length) {
        std::cout << length << " " << first[length] << "\n";
    }
}
