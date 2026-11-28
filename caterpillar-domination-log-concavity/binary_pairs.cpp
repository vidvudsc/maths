// Exact complementary-bit rank checks, joining two independently chosen half chains.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Matrix = std::array<int, 4>;
using Half = std::array<int, 20>;  // five ranks, four ordered replica states
const std::array<Matrix, 6> matrices{{
    {1,0,0,0}, {1,1,0,0}, {1,0,1,0}, {1,1,1,0}, {1,1,1,1}, {1,0,0,1}
}};

Half extend(const Half& input, int length, const Matrix& zero, const Matrix& one) {
    Half result{};
    for (int k = 0; k <= length; ++k) {
        for (int p = 0; p < 4; ++p) {
            const int weight = input[4*k+p];
            for (int q = 0; q < 4; ++q) {
                const int left = 2*(p/2) + q/2;
                const int right = 2*(p%2) + q%2;
                result[4*k+q] += weight * zero[left] * one[right];
                result[4*(k+1)+q] += weight * one[left] * zero[right];
            }
        }
    }
    const int divisor = std::accumulate(result.begin(), result.end(), 0, std::gcd<int,int>);
    if (!divisor) throw std::logic_error("zero half");
    for (int& value : result) value /= divisor;
    return result;
}

void check_pairs(const std::set<Half>& halves, int m) {
    std::vector<Half> duals;
    for (const auto& right : halves) {
        Half dual{};
        for (int i = 0; i <= m; ++i) {
            for (int q = 0; q < 4; ++q) {
                dual[4*i+q] = right[4*(m-i)+q];
                if (i < m) dual[4*i+q] -= right[4*(m-i-1)+q];
            }
        }
        duals.push_back(dual);
    }
    std::int64_t cases = 0;
    for (const auto& left : halves) {
        for (const auto& dual : duals) {
            std::int64_t score = 0;
            for (int i = 0; i < 4*(m+1); ++i)
                score += std::int64_t(left[i])*dual[i];
            if (score < 0) throw std::logic_error("negative central difference");
            ++cases;
        }
    }
    std::cout << 2*m << " bits, " << halves.size() << " halves, "
              << cases << " ordered pairs passed\n";
}

int main() {
    const std::array<std::array<int,2>,2> vectors{{{1,0}, {1,1}}};
    std::set<Half> halves;
    for (const auto& a : vectors) {
        for (const auto& b : vectors) {
            Half start{};
            for (int q = 0; q < 4; ++q) {
                start[q] = a[q/2]*b[q%2];
                start[4+q] = b[q/2]*a[q%2];
            }
            halves.insert(start);
        }
    }
    for (int m = 1; m <= 4; ++m) {
        check_pairs(halves, m);
        if (m == 4) break;
        std::set<Half> next;
        for (const auto& half : halves)
            for (const auto& a : matrices)
                for (const auto& b : matrices)
                    next.insert(extend(half, m, a, b));
        halves.swap(next);
    }
}
