// Exact integer interval filter for the medium-support blocks in latent_gaps.py.
// Pascal updates are exact. Determinants use 28 leading bits per entry with
// outward integer bounds. Python checks any undecided rank at full precision.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;

struct Count {
    std::array<Word, 16> words{};
    int used = 0;

    void from_hex(const std::string& value) {
        for (int end = value.size(); end > 0; end -= 16) {
            int start = std::max(0, end-16);
            words.at(used++) = std::stoull(value.substr(start, end-start), nullptr, 16);
        }
        while (used && !words[used-1]) --used;
    }
    void add(const Count& other) {
        int length = std::max(used, other.used);
        Word carry = 0;
        for (int i=0; i<length; ++i) {
            Wide sum = Wide(words[i]) + other.words[i] + carry;
            words[i] = Word(sum);
            carry = Word(sum >> 64);
        }
        used = length;
        if (carry) words.at(used++) = carry;
    }
    int bits() const {
        return used ? 64*used - __builtin_clzll(words[used-1]) : 0;
    }
    Word shifted(int shift) const {
        int index = shift/64, offset = shift%64;
        if (index>=used) return 0;
        Word result = words[index] >> offset;
        if (offset && index+1<used) result |= words[index+1] << (64-offset);
        return result;
    }
};

using Row = std::array<Count, 4>;

bool strict_hessians(const Row& z, const Row& x, const Row& xx) {
    int bits = 0;
    for (auto row : {&z,&x,&xx})
        for (const auto& value : *row) bits = std::max(bits, value.bits());
    int shift = std::max(0, bits-28);
    // Lower and upper entries use the same implicit positive unit 2^shift.
    Wide lo[3][4], hi[3][4];
    int r = 0;
    for (auto row : {&z,&x,&xx}) {
        for (int i=0; i<4; ++i) {
            lo[r][i] = (*row)[i].shifted(shift);
            hi[r][i] = lo[r][i] + (shift != 0);
        }
        ++r;
    }
    auto positive = [&](bool lower) {
        auto& t = lower ? lo : hi;
        Wide w=t[0][0], a=t[1][0], d=t[2][0], b=t[0][2], c=t[0][1];
        Wide g=t[0][3], e=t[1][2], f=t[1][1];
        if (lower) return w*d*g*g + 2*a*c*e*g + 2*a*b*f*g + 2*b*c*e*f;
        return 2*w*e*f*g + a*a*g*g + 2*b*c*d*g + b*b*f*f + c*c*e*e;
    };
    // With neither mark pinned the Hessian order is y,u,v,x. Positive g
    // and the first test give a positive third leading minor. The next
    // comparison certifies the required negative fourth leading minor.
    if (!lo[0][3] || 2*lo[0][2]*lo[0][1] <= hi[0][0]*hi[0][3] ||
        positive(true) <= positive(false)) return false;
    // With one mark pinned the leading 2x2 determinant is -g^2.
    for (int i : {1,2})
        if (2*lo[1][i]*lo[0][3]*lo[1][3] <=
            hi[0][i]*hi[1][3]*hi[1][3] + hi[2][i]*hi[0][3]*hi[0][3])
            return false;
    return lo[1][3]*lo[1][3] > hi[0][3]*hi[2][3];
}

int main() {
    int block, last;
    std::uint64_t checks = 0, uncertain = 0;
    while (std::cin >> block >> last) {
        std::vector<Row> selected(last+3), omitted(last+3), all(last+3);
        for (auto* table : {&selected,&omitted})
            for (auto& row : *table)
                for (auto& value : row) {
                    std::string hex;
                    if (!(std::cin >> hex)) return 2;
                    value.from_hex(hex);
                }
        for (int a=48; a<637; ++a) {
            for (int k=0; k<=last+2; ++k)
                for (int s=0; s<4; ++s) {
                    all[k][s]=selected[k][s];
                    all[k][s].add(omitted[k][s]);
                }
            for (int k=0; k<=last; ++k) {
                ++checks;
                if (!strict_hessians(all[k], all[k+1], all[k+2])) {
                    std::cout << block << ' ' << a << ' ' << k << '\n';
                    ++uncertain;
                }
            }
            for (int k=last+2; k>0; --k)
                for (int s=0; s<4; ++s)
                    selected[k][s].add(selected[k-1][s]);
        }
    }
    std::cerr << checks << " rank checks, " << uncertain << " exact fallbacks\n";
}
