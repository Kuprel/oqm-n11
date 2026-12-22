// Exact evaluator for d=2. Input is the histogram from directions.py.
// Each quadratic-field value is stored as a+b sqrt(10). Odd raw moments
// vanish before mixing. Integrate the two mixture weights by the arcsine law.
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <string>
#include <stdexcept>
using Z=mpz_class;
using Vec=std::vector<Z>;
struct Quad { Z a,b; };
void mul(Quad& x, long a, long b) {
    Z u=x.a*a+x.b*(10*b);
    x.b=x.b*a+x.a*b;
    x.a.swap(u);
}
Z bin(int n, int k) {
    Z x; mpz_bin_uiui(x.get_mpz_t(),n,k); return x;
}
Z ipow(Z a, unsigned long b) {
    Z v; mpz_pow_ui(v.get_mpz_t(),a.get_mpz_t(),b); return v;
}
Z divide(const Z& a,const Z& b) {
    if(b==0 || !mpz_divisible_p(a.get_mpz_t(),b.get_mpz_t())) throw std::runtime_error("bad divisor");
    Z x;mpz_divexact(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return x;
}
int main(int argc,char** argv) {
    int k=argc==2?std::stoi(argv[1]):128;
    if(k<1 || k>128) throw std::invalid_argument("use an order from 1 through 128");
    const int n=2*k;
    long den, len, cnt;
    if(!(std::cin>>den>>len>>cnt) || den!=2916 || len!=2726 || cnt!=65536)
        throw std::invalid_argument("expected the order-two direction table");
    std::vector<Vec> H(n+1);
    for(int r=0;r<=n;r+=2) H[r].assign(r+1,0);
    for(int t=0;t<len;++t) {
        long a,b,c,d,w;
        if(!(std::cin>>a>>b>>c>>d>>w)) throw std::runtime_error("short input");
        if (a < -100000 || a > 100000 || b < -100000 || b > 100000 ||
            c < -100000 || c > 100000 || d < -100000 || d > 100000 || w<1 || w>cnt)
            throw std::invalid_argument("unexpected field coefficient");
        // Merge conjugates. The coefficient of sqrt(10) cancels in the sum.
        if(b<0 || (b==0 && d<0)) continue;
        if(b!=0 || d!=0) w*=2;
        Quad mid{w,0};
        for(int j=0;j<=n;++j){
            Quad p=mid;
            if(j%2) mul(p,a,b);
            for(int r=j+(j%2);r<=n;r+=2) {
                H[r][j]+=p.a;
                mul(p,a,b);mul(p,a,b);
            }
            mul(mid,c,d);
        }
    }
    if(H[0][0]!=cnt) throw std::runtime_error("normalization");
    // Weight the coefficient of u^j in E[(X+uY)^r] by binom(2r,r).
    for(int r=0;r<=n;r+=2){
        Z t=bin(2*r,r);
        for(int j=0;j<=r;++j) H[r][j]*=t*bin(r,j);
    }
    std::cerr<<"raw moments done\n";
    Vec M(n+1);
    for(int r=0;r<=n;r+=2)
        for(int i=0;i<=r;++i)
            for(int j=0;j<=n-r;++j)
                M[i+j]+=H[r][i]*H[n-r][j];
    // Reverse the binomial expansion, retaining a common denominator.
    Z l=1;
    for(int j=0;j<=n;++j) l=lcm(l,bin(n,j));
    Z scale=Z(cnt)*cnt*ipow(4*den,n)*l;
    Z g=scale;
    for(int j=0;j<=n;++j){
        M[j]*=divide(l,bin(n,j));
        g=gcd(g,M[j]);
    }
    scale=divide(scale,g);
    std::cout<<scale<<"\n";
    for(auto& t:M){t=divide(t,g);std::cout<<t<<"\n";}
    std::cout.flush();
    std::cerr<<"Hankel order "<<k+1<<" with "<<mpz_sizeinbase(scale.get_mpz_t(),2)<<"-bit denominator\n";
    // Desnanot--Jacobi on contiguous Hankel minors. A zero internal
    // minor would stop the calculation rather than silently divide by zero.
    Vec prev(n+3,1),cur=M;
    for(int r=1;r<=k;++r){
        Vec next(n+1-2*r);
        for(int j=0;j<=n-2*r;++j){
            next[j]=divide(cur[j]*cur[j+2]-cur[j+1]*cur[j+1],prev[j+2]);
            if(j%2==0 && next[j]<=0)throw std::runtime_error("not positive");
        }
        prev.swap(cur);cur.swap(next);
        if(r%16==0) std::cerr<<"det "<<r+1<<" "<<mpz_sizeinbase(cur.front().get_mpz_t(),2)<<" bits\n";
    }
    // The deleted first coordinate leaves the order-k minor of shift 2.
    mpq_class z(cur[0],prev[2]*scale); z.canonicalize();
    std::cout<<z<<"\n";
    Z base=ipow(10,36);
    Z target=z.get_num()*ipow(base,n)/z.get_den();
    Z b;
    mpz_root(b.get_mpz_t(), target.get_mpz_t(), n);
    std::cerr<<"floor(10^36 * B) = "<<b<<"\n";
}
