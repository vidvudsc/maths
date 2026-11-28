// Enumerate every ordered caterpillar component after cutting support-support edges.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Count = std::uint64_t;
using Poly = std::array<Count, 61>;
using Wide = unsigned __int128;

struct Audit {
    int limit;
    std::vector<int> spine;
    Poly visited{}, equalities{}, fingerprint{};
    static constexpr Count point = 131;

    void check(int n, int gamma, const Poly& active, const Poly& absent) {
        ++visited[n];
        auto d = [&](int k) { return active[k] + absent[k]; };
        if (d(n) != 1 || d(n-1) != static_cast<Count>(n) || !d(gamma) || d(gamma-1))
            throw std::logic_error("boundary coefficient mismatch");
        // Polynomial evaluation is deliberately modulo 2^64.
        Count value = 0;
        for (int k=n; k>=gamma; --k) value = point*value+d(k);
        fingerprint[n] += value*powers[gamma];
        for (int k = gamma+1; k < n; ++k) {
            Wide lhs = Wide(d(k))*d(k), rhs = Wide(d(k-1))*d(k+1);
            if (lhs < rhs) {
                std::cerr << "Failure at rank " << k << " of spine";
                for (int a : spine) std::cerr << ' ' << a;
                std::cerr << " with counts " << d(k-1) << ' ' << d(k) << ' ' << d(k+1) << '\n';
                throw std::logic_error("log-concavity failure");
            }
            equalities[n] += (lhs == rhs);
        }
    }

    // At the next support, selectedBase includes that vertex and zero leaves.
    // If it is absent, forcedBase describes compatible choices to its left.
    void attach(int baseOrder, int gamma, Poly selectedBase, const Poly& forcedBase) {
        spine.push_back(0);
        for (int a=1; baseOrder+a <= limit; ++a) {
            int n = baseOrder+a;
            spine.back() = a;
            for (int k=n; k>0; --k) selectedBase[k] += selectedBase[k-1];
            Poly absent{};
            for (int k=a; k<=n; ++k) absent[k] = forcedBase[k-a];
            check(n, gamma, selectedBase, absent);
            if (n+3 <= limit) extend(n, gamma, selectedBase, absent);
        }
        spine.pop_back();
    }

    void extend(int n, int gamma, Poly active, Poly dominated) {
        const auto prefixLength = spine.size();
        Poly waiting{};
        for (int r=1; n+r+2<=limit; ++r) {
            spine.push_back(0);
            Poly next{};
            for (int k=1; k<=n+r; ++k)
                next[k] = active[k-1]+dominated[k-1]+waiting[k-1];
            waiting = dominated;
            dominated = active;
            active = next;
            Poly selectedBase{}, forcedBase{};
            for (int k=0; k<=n+r; ++k) {
                forcedBase[k] = active[k]+dominated[k];
                selectedBase[k+1] = forcedBase[k]+waiting[k];
            }
            attach(n+r+1, gamma+1+r/3, selectedBase, forcedBase);
        }
        spine.resize(prefixLength);
    }

    Poly powers{};

    // Independent aggregate obtained by the gap generating function, indexed only by order.
    void checkFingerprint() const {
        Poly walk{}, choices{}, accumulatedActive{}, accumulatedAbsent{};
        walk[0] = choices[0] = 1;
        for (int i=1; i<=limit; ++i) {
            choices[i] = choices[i-1]*(1+point);
            for (int step=1; step<=3 && step<=i; ++step)
                walk[i] += point*walk[i-step];
        }
        auto runValue = [&](int r, int p, int q) {
            Count value = (r==1 && (p || q)) || (r==2 && p && q);
            for (int i=0; i<=1+p; ++i)
                for (int j=0; j<=1+q && i+j<=r-1; ++j)
                    value += point*walk[r-1-i-j];
            return value;
        };
        for (int n=2; n<=limit; ++n) {
            Count active = point*choices[n-1], absent = powers[n-1];
            for (int a=1; a<n; ++a) {
                for (int r=1; n-a-r-1>=2; ++r) {
                    int old=n-a-r-1;
                    Count left=accumulatedActive[old], right=accumulatedAbsent[old];
                    Count mixed=runValue(r,1,0);
                    active += point*choices[a]*(runValue(r,1,1)*left+mixed*right);
                    absent += powers[a]*(mixed*left+runValue(r,0,0)*right);
                }
            }
            accumulatedActive[n]=active;
            accumulatedAbsent[n]=absent;
            if (active+absent!=fingerprint[n])
                throw std::logic_error("independent polynomial fingerprint mismatch");
        }
    }

    void run() {
        powers[0]=1;
        for (int i=1; i<=limit; ++i) powers[i]=powers[i-1]*point;
        Poly selected{}, forced{};
        selected[1] = forced[0] = 1;
        attach(1, 1, selected, forced);
        checkFingerprint();
        Poly expected{};
        Count total=0, ties=0;
        for (int n=2; n<=limit; ++n) {
            expected[n]=1;
            for (int a=1; a<n; ++a)
                for (int r=1; a+r+1<=n; ++r)
                    expected[n] += expected[n-a-r-1];
            if (expected[n]!=visited[n]) throw std::logic_error("incomplete enumeration");
            total += visited[n];
            ties += equalities[n];
        }
        std::cout << total << " ordered components through order " << limit
                  << ", " << ties << " interior equalities, zero failures\n";
    }
};
int main(int argc, char** argv) {
    int n = argc==2 ? std::atoi(argv[1]) : 30;
    if (n<2 || n>60) return 2;
    Audit audit{};
    audit.limit=n;
    audit.run();
}
