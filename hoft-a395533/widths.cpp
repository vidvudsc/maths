// Enumerate the signed summands in the defining final width.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using std::int64_t;
    constexpr int64_t limit = 11'890'646'454;
    constexpr int64_t block = 1 << 18;
    std::vector<std::int32_t> width(block);
    std::vector<int64_t> next(1), first(15);
    int64_t run = 0;
    for (int64_t lo = 1; lo <= limit; lo += block) {
        const int64_t hi = std::min(limit, lo + block - 1);
        std::fill(width.begin(), width.end(), 0);
        for (int64_t j = next.size(); j * (j + 1) / 2 <= hi; ++j) {
            next.push_back(j * (j + 1) / 2);
        }
        for (int64_t j = 1; j < static_cast<int64_t>(next.size()); ++j) {
            const int sign = j % 2 ? 1 : -1;
            int64_t n = next[j];
            for (; n <= hi; n += j) width[n - lo] += sign;
            next[j] = n;
        }
        for (int64_t n = lo; n <= hi; ++n) {
            if (width[n - lo] != 0) {
                ++run;
            } else {
                if (run > 0 && run < 15 && first[run] == 0) first[run] = n - run;
                run = 0;
            }
        }
    }
    for (int length = 1; length <= 14; ++length) {
        std::cout << length << " " << first[length] << "\n";
    }
}
