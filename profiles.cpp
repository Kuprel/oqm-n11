// Independent integer enclosures of the odd spherical harmonic coefficients.
// Uses the height profiles and associated Legendre recurrences from Marseille
// Team Maths, Hexagon 2612.01243v1, appendix on projection intervals.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

namespace {
constexpr int N=1024, H=128, K=1023, bits=1800;
using Z=mpz_class;
using Word=int64_t;
using Wide=__int128;
constexpr Word S=Word(1)<<45;
const Z unit=Z(1)<<bits;
void require(bool ok) { if(!ok) throw runtime_error("failed bound"); }

struct Interval {
    Z l, h;
    Interval()=default;
    Interval(Z a, Z b): l(std::move(a)), h(std::move(b)) {}
    Interval operator-() const { return {-h,-l}; }
    Interval operator+(const Interval& b) const { return {l+b.l,h+b.h}; }
    Interval operator-(const Interval& b) const { return {l-b.h,h-b.l}; }
    Interval scale(long a, long b=1) const {
        if (a<0) return -scale(-a,b);
        require(b>0);
        if (b==1) return {l*a,h*a};
        // GMP integer division truncates toward zero.
        return {(l*a)/b-1,(h*a)/b+1};
    }
    Interval timesPositive(const Interval& b) const {
        require(b.l>=0);
        return {(l*(l<0?b.h:b.l))>>bits, ((h*(h<0?b.l:b.h))>>bits)+1};
    }
    Word word() const {
        require(l<=h && (h-l)*long(S)<=unit);
        Z v=l>>(bits-45);
        require(abs(v)<=long(2*S+1));
        return v.get_si();
    }
};
const Interval one{unit,unit};
Interval radical(const Z& a, const Z& b) {
    require(a>=0 && b>0);
    Z t=(a<<(2*bits))/b;
    Z u=sqrt(t);
    return {u,u+1};
}
Interval root(const Interval& a) {
    require(a.l>=0);
    Z u=a.l<<bits,v=a.h<<bits;
    return {sqrt(u),sqrt(v)+1};
}
Interval divide(const Interval& a,const Interval& b) {
    require(a.l>=0 && b.l>0);
    return {(a.l<<bits)/b.h,(a.h<<bits)/b.l+1};
}
Interval atanSmall(const Interval& x) {
    // atan x = 2 atan(x/(1+sqrt(1+x^2))).
    auto a=divide(x,one+root(one+x.timesPositive(x)));
    auto sq=a.timesPositive(a);
    require(sq.h*4<unit);
    Interval s{0,0},p=a;
    for (int j=0;j<1100;++j) {
        s=s+p.scale(j%2?-1:1,2*j+1);
        p=p.timesPositive(sq);
        if (p.h<10) return Interval{s.l-p.h,s.h+p.h}.scale(2);
    }
    throw runtime_error("arctan tail");
}
Interval cosine(int i) {
    i=(i%(2*N)+2*N)%(2*N);
    if(i>N) return cosine(2*N-i);
    if(i>N/2) return -cosine(N-i);
    if(i==N/2) return {0,0};
    if(i==0) return one;
    return root((one+cosine(2*i)).scale(1,2));
}

struct Height {
    array<Interval,K+4> power, integral;
    explicit Height(int k) {
        auto r=radical(H*H-k*k,H*H);
        power[0]=one;
        power[1]=r;
        integral[0]=atanSmall(r.scale(H,H+k)).scale(2);
        integral[1]=one.scale(H-k,H);
        for(int j=2;j<K+4;++j) {
            power[j]=power[j-2].scale(H*H-k*k,H*H);
            integral[j]=integral[j-2].scale(j-1,j)-power[j-1].scale(k,j*H);
        }
    }
};
using Line=array<Word,2*H+1>;
// At fixed order m compute all odd degrees n >= m. The previous two
// values suffice. The integral at a negative height follows by parity.
void vertical(int m, const vector<Height>& heights, vector<Line>& table,
              const vector<Z>& factorial, const Z& odd) {
    vector<Interval> norm(K+1),atZero(K+1);
    Z odd2=odd*odd;
    for(int n=m+(m%2==0);n<=K;n+=2)
        norm[n]=radical(odd2*(2*n+1)*factorial[n-m],factorial[n+m]);
    for(int j=0;j<(int)heights.size();++j) {
        const auto& height=heights[j];
        const long s=m%2?-1:1;
        Interval A=height.power[m].scale(s), B=A.scale((2*m+1)*j,H);
        Interval U=height.integral[m+1].scale(s), V=height.power[m+2].scale(s*(2*m+1),m+2);
        for(int n=m;n<=K;++n) {
            if(n>=m+2) {
                auto W=B.scale(long(2*n-1)*(H*H-j*j),long(H)*H*(n+1)*(n-m))
                      +U.scale(long(n-2)*(n+m-1),long(n+1)*(n-m));
                auto C=B.scale((2*n-1)*j,H*(n-m))-A.scale(n+m-1,n-m);
                A=std::move(B); B=std::move(C); U=std::move(V); V=std::move(W);
            }
            if(!(n%2)) continue;
            auto v=(n==m?U:V).timesPositive(norm[n]);
            if(j==0) atZero[n]=v;
            table[n][H+j]=v.word();
            table[n][H-j]=(m%2?atZero[n].scale(2)-v:v).word();
        }
    }
}
struct Entry { Wide dot=0, err=0, energy=0; };
using Weight=array<Word,2*H+1>;
using Profile=array<int,N>;
struct Term {int height; Word c,s;};
using Modes=vector<Term>;

// Aggregate equal heights before any products. For each component, the
// original sum has 1024 terms of absolute value at most (2S+1)(S+1).
Modes modes(int m,const Profile& p,const array<Word,N>& cosines) {
    Weight c{},s{};
    for(int j=0;j<N;++j) {
        c[p[j]]+=cosines[(m*j)%N];
        s[p[j]]+=cosines[(m*j+3*N/4)%N];
    }
    Modes out;
    for(int j=0;j<=2*H;++j) if(c[j]||s[j]) out.push_back({j,c[j],s[j]});
    return out;
}
array<Word,2> component(const Line& v,const Modes& modes,Word sinc) {
    Wide c=0,s=0;
    for(const auto& t:modes) {
        c+=Wide(t.c)*v[t.height];
        s+=Wide(t.s)*v[t.height];
    }
    auto scaled=[&](Wide z)->Word {
        // Two signed truncations at precision S. See the error bound in the note.
        Wide a=z/(N*S);
        Wide b=(a*sinc)/S;
        require(b>=-3*S && b<=3*S);
        return Word(b);
    };
    return {scaled(c),scaled(s)};
}
void merge(Entry& out,Word a,Word b,int mult) {
    constexpr Word error=16;
    auto small=[](Word x)->Wide { return max<Word>(0,abs(x)-16); };
    out.dot+=mult*Wide(a)*b;
    out.err+=mult*Wide(error)*(abs(a)+abs(b)+error);
    out.energy+=mult*(small(a)*small(a)+small(b)*small(b));
}
Word floor_pow(Wide z,int n) {
    const Wide base=Wide(1)<<n;
    Wide v=z/base-((z<0 && z%base!=0)?1:0);
    require(v>=INT64_MIN && v<=INT64_MAX);
    return Word(v);
}
}
int main(int argc, char** argv) {
    // The original archive has 92 profile pairs. The independent response
    // certificate supplies its own count before the two lists of profiles.
    int pairs=92;
    if(argc!=1) {
        require(argc==2 && string(argv[1])=="--batch");
        require(bool(cin>>pairs) && pairs>0 && pairs<=4096);
    }
    vector<Profile> p(2*pairs);
    int height=0;
    for(auto& row:p) for(int j=0;j<N/2;++j) {
        int y; require(bool(cin>>y) && abs(y)<H);
        height=max(height,abs(y));
        row[j]=H+y; row[j+N/2]=H-y;
    }
    vector<Height> heights;
    heights.reserve(height+1);
    for(int j=0;j<=height;++j) heights.emplace_back(j);
    auto pi=atanSmall(one).scale(4);
    vector<Z> factorial(2*K+1);
    factorial[0]=1;
    for(int j=1;j<=2*K;++j) factorial[j]=factorial[j-1]*j;
    array<Word,N> trig{};
    for(int j=0;j<N;++j) trig[j]=cosine(2*j).word();
    vector<vector<Entry>> sums(K+1,vector<Entry>(pairs));
    vector<Line> table(K+1);
    Z odd=1;
    for(int m=0;m<=K;++m) {
        if(m%32==0) cerr<<"order "<<m<<endl;
        if(m) odd*=2*m-1;
        vertical(m,heights,table,factorial,odd);
        Word sinc=m?divide(cosine(N/2-m).scale(N),pi.scale(m)).word():S;
        require(0<=sinc && sinc<=S+1);
        for(int i=0;i<pairs;++i) {
            auto f=modes(m,p[i],trig),g=modes(m,p[i+pairs],trig);
            for(int n=m+(m%2==0);n<=K;n+=2) {
                auto a=component(table[n],f,sinc),b=component(table[n],g,sinc);
                merge(sums[n][i],a[0],b[0],m?2:1);
                if(m) merge(sums[n][i],a[1],b[1],2);
            }
        }
        if(m%2) {
            cout<<m;
            for(const auto& e:sums[m])
                cout<<' '<<floor_pow(e.dot-e.err,39)<<' '<<-floor_pow(-e.dot-e.err,39)
                    <<' '<<floor_pow(e.energy,40);
            cout<<endl;
        }
    }
}
