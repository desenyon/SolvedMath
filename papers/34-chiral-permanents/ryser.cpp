// Independent numerical cross-check. Compile with
// g++ -O3 -std=c++17 -ftrapv ryser.cpp -lgmpxx -lgmp -o ryser
#include <gmpxx.h>
#include <array>
#include <complex>
#include <iostream>
#include <stdexcept>
#include <vector>
using G = std::complex<long>;
using M = std::vector<std::vector<G>>;
using R = std::array<G,2>;
using Z = mpz_class;

M gram(const std::vector<R>& a) {
    M result(a.size(), std::vector<G>(a.size()));
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < a.size(); ++j)
            for (size_t k = 0; k < 2; ++k)
                result[i][j] += a[i][k]*std::conj(a[j][k]);
    return result;
}
M kron(const M& a, const M& b) {
    auto n = a.size()*b.size(), m = b.size();
    M result(n, std::vector<G>(n));
    for (size_t i=0;i<n;++i)
        for (size_t j=0;j<n;++j)
            result[i][j] = a[i/m][j/m] * b[i%m][j%m];
    return result;
}
void check(const char* name, const M& a, const char* re, long im=0) {
    const unsigned n = a.size();
    if (n > 25 || !n) throw std::runtime_error("size");
    std::vector<G> sums(n);
    Z p = 0, q = 0;
    for (unsigned k=1;k<(1u<<n);++k) {
        unsigned mask = k^(k>>1);
        unsigned j = __builtin_ctz(k);
        long sign = mask & (1u<<j) ? 1 : -1;
        for (unsigned i=0;i<n;++i) sums[i] += sign*a[j][i];
        bool zero = false;
        for (auto& z : sums) if (z == G(0)) { zero = true; break; }
        if (zero) continue;
        Z r = (n^k)&1 ? -1 : 1, t=0;
        for (auto& z : sums) {
            if (z.imag() == 0) { r *= z.real(); t *= z.real(); }
            else {
                Z u = r*z.real()-t*z.imag();
                t = r*z.imag()+t*z.real();
                r = u;
            }
        }
        p+=r;
        q+=t;
    }
    std::cout << name << "  (" << p << ", " << q << ")" << std::endl;
    if (p != Z(re) || q != im) throw std::runtime_error("mismatch");
}
int main() {
    R u{1,0}, v{0,1}, w{1,1}, x{1,G(1,1)};
    M a=gram({u,w,x}), at=a, b=gram({u,u,u,v,w,x});
    for (auto& r : at) for (G& z:r) z=std::conj(z);
    M t{{1,1,1},{1,1,1},{0,1,2}};
    M s{{0,1,1,1,4},{-1,0,-4,1,-1},{-1,4,0,-2,0},
        {-1,-1,2,0,0},{-4,1,0,0,0}};
    check("B",b,"432");
    check("T",t,"6");
    check("A x A",kron(a,a),"430137600");
    check("conj(A) x A",kron(at,a),"430137600");
    check("A x B",kron(a,b),"1012180975876915200");
    check("conj(A) x B",kron(at,b),"1012181006333952000");
    check("T x B",kron(t,b),"441700598292480",-298598400);
    check("S x S",kron(s,s),"105856963956021657600");
}
