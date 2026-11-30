// Independent threshold verifier for Shallit's signed maximum at order 20.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Wide = unsigned __int128;
using SignedWide = __int128;
using Integer = std::int64_t;
constexpr int n = 20, width = 2 * n - 1, denominator = 64, scale = 4;
constexpr Integer witness_det = 6131066257801;
using Row = std::array<int, n>;
using RealRow = std::array<double, n>;

struct Search {
    std::array<int, width> word{}, order{};
    std::array<int, n> row_start{};
    std::array<bool, 2> seen_parity{};
    std::array<Row, n> rows{};
    std::array<RealRow, n> orthogonal{}, coefficients{};
    std::array<double, n> norms{};
    std::array<Wide, n+1> unconstrained{};
    Wide threshold;
    Integer seeds = 0, leaves = 0, violations = 0;

    explicit Search(Integer target) : threshold(Wide(target) * target) {
        unconstrained[0] = 1;
        for (int k = 1; k <= n; ++k) {
            threshold *= scale;
            unconstrained[k] = unconstrained[k-1] * (scale*n);
        }
        int left = (n-1)/2, right = left+n-1;
        row_start[0] = left;
        for (int j = 0; j < n; ++j) order[j] = left+j;
        for (int j = n; j < width; ++j) {
            if ((j-n)%2 == 0 && right+1 < width) {
                order[j] = ++right;
                row_start[j-n+1] = right-n+1;
            } else {
                order[j] = --left;
                row_start[j-n+1] = left;
            }
        }
    }

    Integer signed_det() const {
        Integer a[n][n];
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j) a[i][j] = word[i+j];
        Integer sign = 1, previous = 1;
        for (int k=0; k+1<n; ++k) {
            int pivot = k;
            while (pivot<n && !a[pivot][k]) ++pivot;
            if (pivot==n) return 0;
            if (pivot!=k) {
                std::swap_ranges(a[k]+k,a[k]+n,a[pivot]+k);
                sign = -sign;
            }
            for (int i=k+1; i<n; ++i)
                for (int j=k+1; j<n; ++j) {
                    SignedWide v = SignedWide(a[i][j])*a[k][k] - SignedWide(a[i][k])*a[k][j];
                    a[i][j] = Integer(v/previous);
                    assert(SignedWide(a[i][j])*previous == v);
                }
            previous = a[k][k];
        }
        return sign*a[n-1][n-1];
    }

    // Propose a combination with floating point. Only the integer residual
    // below participates in a pruning decision.
    int scaled_bound(int k) {
        auto &v = orthogonal[k], &c = coefficients[k];
        c.fill(0);
        c[k] = 1;
        for (int j=0; j<n; ++j)
            v[j] = rows[k][j] = word[row_start[k]+j];
        for (int i=0; i<k; ++i) {
            if (norms[i] < 1e-14) continue;
            double dot = 0;
            for (int j=0; j<n; ++j) dot += rows[k][j]*orthogonal[i][j];
            double t = dot/norms[i];
            for (int j=0; j<n; ++j) v[j] -= t*orthogonal[i][j];
            for (int j=0; j<=i; ++j) c[j] -= t*coefficients[i][j];
        }
        norms[k] = 0;
        for (double x : v) norms[k] += x*x;

        std::array<int,n> numerators{};
        for (int i=0; i<k; ++i) {
            if (!std::isfinite(c[i]) || std::abs(c[i]) > 1000) return n*scale;
            numerators[i] = int(std::lround(denominator*c[i]));
        }
        Integer squared = 0;
        for (int j=0; j<n; ++j) {
            int x = denominator*rows[k][j];
            for (int i=0; i<k; ++i) x += numerators[i]*rows[i][j];
            squared += Integer(x)*x;
        }
        constexpr int divisor = denominator*denominator;
        Integer rounded_up = (squared*scale+divisor-1)/divisor;
        return int(std::min<Integer>(n*scale,rounded_up));
    }

    void visit(int depth, Wide product, Integer target) {
        int pos = order[depth], parity = pos%2;
        bool seen = seen_parity[parity];
        seen_parity[parity] = true;
        for (int entry : {1,-1}) {
            if (entry < 0 && !seen) continue;
            word[pos] = entry;
            if (depth+1 < n) { visit(depth+1,product,target); continue; }
            int k = depth+1-n;
            if (!k) ++seeds;
            Wide next = product*scaled_bound(k);
            if (next*unconstrained[n-1-k] < threshold) continue;
            if (depth+1 < width) { visit(depth+1,next,target); continue; }
            ++leaves;
            if (std::abs(signed_det()) >= target) ++violations;
        }
        seen_parity[parity] = seen;
    }
};

int main() {
    Search search(witness_det);
    search.visit(0,1,witness_det);
    std::cout << "normalized central rows " << search.seeds << "\n"
              << "complete matrices evaluated " << search.leaves << "\n"
              << "sign matrices meeting threshold " << search.violations << "\n";
    return search.violations != 0;
}
