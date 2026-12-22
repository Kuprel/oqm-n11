// Integer enclosures of the dense response grid. See README.md for the error proof.
// Uses the height profiles and associated Legendre recurrences from Marseille
// Team Maths, Hexagon 2612.01243v1, appendix on projection intervals.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

namespace {
constexpr int N=2048, H=512, K=1023, bits=256;
using Z=mpz_class;
using Word=int64_t;
using Wide=__int128;
constexpr Word S=Word(1)<<45;
const Z unit=Z(1)<<bits;
#define require(ok) do { if(!(ok)) {cerr<<"failed "<<__LINE__<<" "<<#ok<<endl; throw runtime_error("failed bound");} } while(0)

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

// Polar degree recurrence on the entire order vector. Signed shifts must
// round down. Split each scaled operand at bit 48 and drop the low product.
static_assert(sizeof(long)==8 && (Wide(-1)>>1)==-1);
constexpr Wide Q=Wide(1)<<96, B=Wide(1)<<48;
inline Wide mul(Wide a,Wide b) {
    Word u=a>>48, v=b>>48;
    Word x=a&(B-1), y=b&(B-1);
    return Wide(u)*v + ((Wide(u)*y+Wide(v)*x)>>48);
}
Wide unpack(const Z& z) {
    require(z>=0 && z<(Z(1)<<110));
    Z high=z>>48;
    return Wide(high.get_ui())*B+(z.get_ui()&((1UL<<48)-1));
}
Wide fixed(const Interval& a) {
    require(a.h>=0 && a.l<=a.h && a.h-a.l<=(unit>>96)); if(a.l<0)return 0;
    return unpack(a.l>>(bits-96));
}
Wide sq(long a,long b=1) {
    require(a>=0 && b>0);
    Z z=(Z(a)<<192)/b;
    return unpack(sqrt(z));
}
struct Start {
    Interval power,integral;
    long j;
    explicit Start(int h): j(h) {
        power=radical(H*H-h*h,H*H);
        integral=atanSmall(power.scale(H,H+h)).scale(2);
    }
    void advance(int n) {
        // n odd, form B_(n+1) using the previous even B and cos^n.
        integral=integral.scale(n,n+1)-power.scale(j,H*(n+1));
        power=power.scale(H*H-j*j,H*H);
    }
};
using Row=array<Wide,H>;
using Record=array<Word,H>;
void grid() {
    vector<Start> init;
    Row t{},q{},q2{};
    for(int j=0;j<H;++j) {
        init.emplace_back(j);
        t[j]=j*(Q/H);
        q2[j]=(H*H-j*j)*(Q/(H*H));
        q[j]=sq(H*H-j*j,H*H);
    }
    vector<Row> a(K+3), next(K+3), integral(K+1);
    a[0].fill(Q);
    Z diag=1, denom=1;
    for(long n=1;n<=K;++n) {
        diag*=2*n-1;
        denom*=2*n;
        if(n%64==1) cerr<<"degree "<<n<<endl;
        Wide scale=sq(2*n+1);
        if(n%2) {
            auto d=radical(diag,denom);
            for(int j=0;j<H;++j) {
                init[j].advance(n);
                integral[n][j]=-fixed(init[j].integral.timesPositive(d));
            }
        }
        for(long m=0;m<=n;++m) {
            const Wide x=sq(n*n-m*m,n*n);
            const Wide y=sq((n+m)*(n+m-1),4*n*n);
            const Wide z=sq((n-m)*(n-m-1),4*n*n);
            const Row &left=a[m?m-1:1], &mid=a[m], &right=a[m+1];
            Row &dst=next[m];
            for(int j=0;j<H;++j) {
                Wide r=mul(z,right[j])-mul(y,m?left[j]:-left[j]);
                dst[j]=mul(t[j],mul(x,mid[j]))+mul(q[j],r);
            }
            if(n%2==0) continue;
            if(m<n) {
                long d=(n+1)*(n+1)*(n*n-m*m);
                Wide b=sq((2*n-1)*(2*n-1),d);
                Wide c=sq((n-2)*(n-2)*((n-1)*(n-1)-m*m),d);
                for(int j=0;j<H;++j)
                    integral[m][j]=mul(b,mul(q2[j],mid[j]))+mul(c,integral[m][j]);
            }
            Record out;
            for(int j=0;j<H;++j) {
                Wide v=mul(scale,integral[m][j]);
                require(-2*Q<=v && v<=2*Q);
                out[j]=(v+(Wide(1)<<50))>>51;
            }
            require(fwrite(out.data(),sizeof(Word),H,stdout)==H);
        }
        swap(a,next);
    }
    require(fflush(stdout)==0);
}

struct Entry { Wide dot=0, err=0, energy=0; };
using Profile=array<int,N>;
struct Term { int h; Word c,s; };
using Modes=vector<Term>;

// For m odd the negative height contributes 2 I(0) - I(|h|).
// For m even the integral is even in the height. Group equal heights.
Modes modes(int m,const Profile& p,const array<Word,N>& cosineTable) {
    Record c{},s{};
    for(int j=0;j<N;++j) {
        Word x=cosineTable[(m*j)%N], y=cosineTable[(m*j+3*N/4)%N];
        if(p[j]<0 && m%2) {
            c[0]+=2*x;
            s[0]+=2*y;
            x=-x;
            y=-y;
        }
        c[abs(p[j])]+=x;
        s[abs(p[j])]+=y;
    }
    Modes out;
    for(int j=0;j<H;++j) if(c[j]||s[j]) out.push_back({j,c[j],s[j]});
    return out;
}
array<Word,2> component(const Record& v,const Modes& mode,Word sinc) {
    Wide c=0,s=0;
    for(const auto& t:mode) {
        c+=Wide(t.c)*v[t.h];
        s+=Wide(t.s)*v[t.h];
    }
    auto scaled=[&](Wide z)->Word {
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
    Wide base=Wide(1)<<n;
    Wide v=z/base-((z<0 && z%base!=0)?1:0);
    require(v>=INT64_MIN && v<=INT64_MAX);
    return Word(v);
}
void evaluate(FILE* input) {
    int pairs;
    require(bool(cin>>pairs) && pairs>0 && pairs<=4096);
    vector<Profile> p(2*pairs);
    for(auto& row:p) for(int j=0;j<N/2;++j) {
        int y;
        require(bool(cin>>y) && -H<y && y<H);
        row[j]=y;
        row[j+N/2]=-y;
    }
    auto pi=atanSmall(one).scale(4);
    array<Word,N> trig{};
    for(int j=0;j<N;++j) trig[j]=cosine(2*j).word();
    vector<vector<Entry>> sums(K+1,vector<Entry>(pairs));
    vector<Record> table(K+1);
    for(int m=0;m<=K;++m) {
        if(m%64==0) cerr<<"order "<<m<<endl;
        Word sinc=m?divide(cosine(N/2-m).scale(N),pi.scale(m)).word():S;
        require(0<=sinc && sinc<=S+1);
        for(int n=m+(m%2==0);n<=K;n+=2) {
            long u=n/2;
            long offset=(u*(u+1)+m)*H*sizeof(Word);
            require(fseek(input,offset,SEEK_SET)==0);
            require(fread(table[n].data(),sizeof(Word),H,input)==H);
            for(Word v:table[n]) require(-2*S<=v && v<=2*S);
        }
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
}

int main(int argc,char** argv) {
    if(argc==2 && string(argv[1])=="--grid") grid();
    else {
        require(argc==3 && string(argv[1])=="--batch");
        FILE* f=fopen(argv[2],"rb");
        require(f!=nullptr);
        setvbuf(f,nullptr,_IONBF,0);
        evaluate(f);
        require(fclose(f)==0);
    }
}
