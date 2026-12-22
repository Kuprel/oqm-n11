// Integer enclosures of projection products for odd +-1 patterns on the cell grid:
// 2,048 longitude sectors times heights k/512. The error bound is proved in Section 6 of paper.md.
// Input on stdin: number of pairs, then for each function 2,048 sectors, each as
//   sign_at_equator  count  k_1 ... k_count      (0 < k_1 < ... < k_count < 512, north side only)
// The southern half follows from oddness. The grid file is the output of dense.cpp --grid at K=2047.
// Output: one line per odd degree n, with n and then "lower upper energy" for each pair in units of 2^-51.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
namespace {
constexpr int N=2048, H=512, K=2047, bits=256;
using Z=mpz_class; using Word=int64_t; using Wide=__int128;
constexpr Word S=Word(1)<<45;
const Z unit=Z(1)<<bits;
#define require(ok) do { if(!(ok)) {cerr<<"failed "<<__LINE__<<" "<<#ok<<endl; throw runtime_error("failed bound");} } while(0)

// Outward intervals at scale 2^-256, only for the 2,048 cosines and the factors sin(x)/x.
struct Interval { Z l,h; };
Interval add(const Interval&a,const Interval&b){return {a.l+b.l,a.h+b.h};}
Interval neg(const Interval&a){return {-a.h,-a.l};}
Interval over(const Interval&a,long p,long q){ // positive rational factor p/q
    require(p>0&&q>0); Interval r; Z x=a.l*p,y=a.h*p;
    mpz_fdiv_q_ui(r.l.get_mpz_t(),x.get_mpz_t(),q); mpz_cdiv_q_ui(r.h.get_mpz_t(),y.get_mpz_t(),q); return r; }
Interval times(const Interval&a,const Interval&b){ // both nonnegative
    require(a.l>=0&&b.l>=0); Interval r; Z x=a.l*b.l,y=a.h*b.h;
    mpz_fdiv_q_2exp(r.l.get_mpz_t(),x.get_mpz_t(),bits); mpz_cdiv_q_2exp(r.h.get_mpz_t(),y.get_mpz_t(),bits); return r; }
Interval divide(const Interval&a,const Interval&b){ // both positive
    require(a.l>=0&&b.l>0); Interval r; Z x=a.l<<bits,y=a.h<<bits;
    mpz_fdiv_q(r.l.get_mpz_t(),x.get_mpz_t(),b.h.get_mpz_t()); mpz_cdiv_q(r.h.get_mpz_t(),y.get_mpz_t(),b.l.get_mpz_t()); return r; }
Interval root(const Interval&a){ require(a.l>=0); Z x=a.l<<bits,y=a.h<<bits; return {sqrt(x),sqrt(y)+1}; }
const Interval one{unit,unit};
Interval arctan(const Interval&x){ // atan x = 2 atan(x/(1+sqrt(1+x^2))), alternating series
    auto a=divide(x,add(one,root(add(one,times(x,x))))); auto q=times(a,a); require(q.h*4<unit);
    Interval s{0,0},p=a;
    for(int j=0;j<1100;++j){ auto t=over(p,1,2*j+1); s=add(s,j%2?neg(t):t); p=times(p,q);
        if(p.h<10) return over(Interval{s.l-p.h,s.h+p.h},2,1); }
    throw runtime_error("arctan tail"); }
Interval cosine(int i){ // cos(i pi / 2048)
    i=((i%(2*N))+2*N)%(2*N);
    if(i>N) return cosine(2*N-i);
    if(i>N/2) return neg(cosine(N-i));
    if(i==N/2) return {0,0};
    if(i==0) return one;
    return root(over(add(one,cosine(2*i)),1,2)); }
Word word(const Interval&a){ require(a.l<=a.h&&(a.h-a.l)*(Z(long(S))<<20)<=unit); Z v; mpz_fdiv_q_2exp(v.get_mpz_t(),a.l.get_mpz_t(),bits-45); return v.get_si(); }

struct Jump { short k,j; signed char d; };   // the value changes by d at height k/512 in sector j
struct Pattern { vector<Jump> jumps; Word err=0; };
struct Term { int k; Word c,s; };
struct Entry { Wide dot=0, err=0, energy=0; };
using Record=array<Word,H>;
// Error of one real component in units of 1/S. Table values are within 0.501/S and the cosines within
// (1+2^-20)/S, with |value|<=2 and |cosine|<=1, so each unit of jump weight costs at most 2.51/S.
// Truncated division, the sine quotient and the last truncation cost at most 1+1.1+1 more.

Pattern readPattern(){
    Pattern p; long weight=0;
    for(int j=0;j<N;++j){
        int s,c; require(scanf("%d %d",&s,&c)==2 && (s==1||s==-1) && 0<=c && c<H);
        p.jumps.push_back({0,short(j),(signed char)s}); ++weight; int prev=0;
        for(int i=0;i<c;++i){ int k; require(scanf("%d",&k)==1 && prev<k && k<H); prev=k; s=-s;
            p.jumps.push_back({short(k),short(j),(signed char)(2*s)}); weight+=2; }
    }
    require(weight<=64L*N); p.err=(3*weight+N-1)/N+4;
    stable_sort(p.jumps.begin(),p.jumps.end(),[](const Jump&a,const Jump&b){return a.k<b.k;});
    return p; }
void modes(int m,const Pattern&p,const array<Word,N>&trig,vector<Term>&out){
    out.clear();
    for(const auto&q:p.jumps){
        if(out.empty()||out.back().k!=q.k) out.push_back({q.k,0,0});
        out.back().c+=q.d*trig[(m*q.j)%N]; out.back().s+=q.d*trig[(m*q.j+3*N/4)%N]; } }
array<Word,2> component(const Record&v,const vector<Term>&t,Word sinc){
    Wide c=0,s=0; for(const auto&x:t){ c+=Wide(x.c)*v[x.k]; s+=Wide(x.s)*v[x.k]; }
    auto scaled=[&](Wide z)->Word{ Wide b=(z/(Wide(N)*S))*sinc/S; require(-3*S<=b&&b<=3*S); return Word(b); };
    return {scaled(c),scaled(s)}; }
Wide small(Word x,Word e){ return max<Word>(0,abs(x)-e); }
void merge(Entry&o,Word a,Word b,Word ea,Word eb,int mult){
    o.dot+=mult*Wide(a)*b; o.err+=mult*(Wide(eb)*abs(a)+Wide(ea)*abs(b)+Wide(ea)*eb); o.energy+=mult*(small(a,ea)*small(a,ea)+small(b,eb)*small(b,eb)); }
Word down(Wide z,int n){ Wide v=z>>n; require(INT64_MIN<=v&&v<=INT64_MAX); return Word(v); }
}
int main(int argc,char**argv){
    static_assert((Wide(-1)>>1)==-1);
    require(argc==2); FILE*f=fopen(argv[1],"rb"); require(f!=nullptr);
    int pairs; require(scanf("%d",&pairs)==1&&0<pairs&&pairs<=4096);
    vector<Pattern> p; for(int i=0;i<2*pairs;++i) p.push_back(readPattern());
    array<Word,N> trig; for(int j=0;j<N;++j) trig[j]=word(cosine(2*j));
    auto pi=over(arctan(one),4,1);
    vector<vector<Entry>> sum((K+1)/2,vector<Entry>(pairs)); vector<Record> table((K+1)/2); vector<Term> a,b;
    for(int m=0;m<=K;++m){
        Word sinc=m? word(divide(over(cosine(N/2-m),N,1),over(pi,m,1))) : S; // sin(m pi/N)/(m pi/N)
        require(0<=sinc&&sinc<=S+1);
        int first=m+(m%2==0);
        for(int n=first;n<=K;n+=2){ long u=n/2,at=(u*(u+1)+m)*H*long(sizeof(Word));
            require(fseek(f,at,SEEK_SET)==0&&fread(table[u].data(),sizeof(Word),H,f)==H);
            for(Word v:table[u]) require(-2*S<=v&&v<=2*S); }
        for(int i=0;i<pairs;++i){ modes(m,p[2*i],trig,a); modes(m,p[2*i+1],trig,b);
            for(int n=first;n<=K;n+=2){ auto x=component(table[n/2],a,sinc),y=component(table[n/2],b,sinc); auto&o=sum[n/2][i];
                merge(o,x[0],y[0],p[2*i].err,p[2*i+1].err,m?2:1); if(m) merge(o,x[1],y[1],p[2*i].err,p[2*i+1].err,2); } }
    }
    for(int n=1;n<=K;n+=2){ printf("%d",n);
        for(const auto&e:sum[n/2]) printf(" %ld %ld %ld",down(e.dot-e.err,39),-down(-e.dot-e.err,39),down(e.energy,40));
        printf("\n"); }
    require(fflush(stdout)==0); fclose(f);
}
