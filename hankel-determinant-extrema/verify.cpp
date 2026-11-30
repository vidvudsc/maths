#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr int capacity = 21;

class Enumeration {
    int n, length;
    int max_gram;
    bool signs_only;
    Integer target;
    std::vector<int> order, starts, word, zeroes;
    std::array<std::array<Integer, capacity>, capacity> triangular{};
    std::array<std::array<int, capacity>, capacity> rows{};
    std::vector<int> min_word, max_word;
    Integer minimum = 0, maximum = 0, leaves = 0, rejected = 0;
    int first_sign[2]{};

    Integer fixed_determinant() const {
        Integer matrix[capacity][capacity];
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j) matrix[i][j] = word[i+j];
        Integer previous=1, sign=1;
        for (int k=0; k+1<n; ++k) {
            int pivot=k;
            while (pivot<n && matrix[pivot][k]==0) ++pivot;
            if (pivot==n) return 0;
            if (pivot!=k) {
                std::swap_ranges(matrix[k]+k, matrix[k]+n, matrix[pivot]+k);
                sign=-sign;
            }
            for (int i=k+1; i<n; ++i)
                for (int j=k+1; j<n; ++j) {
                    Wide v=Wide(matrix[k][k])*matrix[i][j]-Wide(matrix[i][k])*matrix[k][j];
                    matrix[i][j]=Integer(v/previous);
                    assert(Wide(matrix[i][j])*previous==v);
                }
            previous=matrix[k][k];
        }
        return sign*matrix[n-1][n-1];
    }
    void record(Integer det, int scalar) {
        std::vector<int> v;
        if (det<minimum || det>maximum) {
            v=word;
            for (int &entry : v) entry*=scalar;
        }
        if (det<minimum) {minimum=det; min_word=v;}
        if (det>maximum) {maximum=det; max_word=v;}
    }
    bool can_reach(Integer gram_minor,int used) const {
        Wide bound=gram_minor;
        for (int i=used; i<n; ++i) bound*=n-zeroes[starts[i]];
        return bound>=Wide(target)*target;
    }
    // Border the exact Gram determinant of the complete rows already exposed.
    // triangular[i][j] is entry (i,j) after i Bareiss elimination steps.
    Integer border(int k) {
        Integer values[capacity]{};
        for (int t=0; t<n; ++t) rows[k][t]=word[starts[k]+t];
        for (int j=0; j<=k; ++j)
            for (int t=0; t<n; ++t) values[j]+=rows[j][t]*rows[k][t];
        Integer previous=1;
        for (int i=0; i<k; ++i) {
            triangular[i][k]=values[i];
            Integer pivot=triangular[i][i];
            for (int j=i+1; j<=k; ++j) {
                Wide v=Wide(pivot)*values[j]-Wide(triangular[i][j])*values[i];
                values[j]=Integer(v/previous);
                assert(Wide(values[j])*previous==v);
            }
            previous=pivot;
        }
        triangular[k][k]=values[k];
        assert(values[k]>=0);
        return values[k];
    }
    void extend(int depth,Integer minor) {
        int pos=order[depth], parity=pos%2;
        int first=std::max(0,pos-n+1), last=std::min(n-1,pos);
        int old_sign=first_sign[parity];
        for (int entry : {0,1,-1}) {
            if (signs_only && entry == 0) continue;
            if (entry<0 && !old_sign) continue;
            word[pos]=entry;
            if (entry) first_sign[parity]=1;
            else for (int i=first; i<=last; ++i) ++zeroes[i];
            int used=std::min(max_gram, std::max(0,depth+1-n));
            if ((entry==0 || depth+1==n) && !can_reach(minor,used)) {
                ++rejected;
            } else if (depth+1<n) {
                extend(depth+1,minor);
            } else {
                Integer next = used < max_gram ? border(used) : minor;
                if (!can_reach(next,std::min(max_gram,used+1))) ++rejected;
                else if (depth+1<length) extend(depth+1,next);
                else {
                    Integer d=fixed_determinant();
                    if (max_gram == n) assert(Wide(d)*d == next);
                    if (std::abs(d) < target) {
                        ++rejected;
                    } else {
                        record(d,1);
                        if (n%2) record(-d,-1);
                        ++leaves;
                    }
                }
            }
            if (!entry) for (int i=first; i<=last; ++i) --zeroes[i];
            first_sign[parity]=old_sign;
        }
    }
    static std::string show(const std::vector<int>& v) {
        std::string out;
        for (int x : v) out+=(x>0?'+':x<0?'-':'0');
        return out;
    }
public:
    Enumeration(int size,Integer bound,bool signs): n(size),length(2*n-1),max_gram(size<=15?size:14),signs_only(signs),target(bound),word(length),zeroes(n) {
        int left=n/2, right=left+n-1;
        for (int i=right; i>=left; --i) order.push_back(i);
        starts.push_back(left);
        while (int(order.size())<length) {
            if (left) {order.push_back(--left); starts.push_back(left);}
            if (right+1<length) {order.push_back(++right); starts.push_back(right-n+1);}
        }
        assert(int(starts.size())==n);
    }
    void run() {
        extend(0,1);
        std::cout<<"order "<<n<<" threshold "<<target<<" leaves "<<leaves<<" pruned "<<rejected
                 <<"\nmin "<<minimum<<" "<<show(min_word)<<"\nmax "<<maximum<<" "<<show(max_word)<<"\n";
    }
};
int main(int argc,char**argv) {
    bool signs = argc == 4 && std::string(argv[3]) == "--signs";
    if (argc != 3 && !signs) return 2;
    int n=std::atoi(argv[1]); Integer b=std::atoll(argv[2]);
    if (n<1 || n>20 || b<=0) return 2;
    Enumeration(n,b,signs).run();
}
