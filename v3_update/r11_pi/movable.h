// Binary C5-commuting transvections. Low five bits are the first 5-cycle.
// v and all its translates span a totally singular subspace. The sum of
// the five translates is zero, so x -> x + sum_i <x,v_i> v_i preserves q.
#include <random>
using E60=std::array<unsigned long long,24>;
using Moves=std::array<unsigned long long,5>;
constexpr unsigned long long EDGE=0x842108421084210ULL;
static inline W rho(W x){return ((x&~EDGE)<<1)|((x&EDGE)>>4);}
static inline int wt60(W x){return __builtin_popcountll(x);}
static Moves translates(W v){
    Moves m{};W t=0;
    for(auto &x:m){x=v;t^=x;v=rho(v);}
    assert(t==0 && v==m[0] && wt60(v)%4==0);
    for(auto x:m)assert(wt60(x&v)%2==0);
    return m;
}
static E60 reduced(E60 e){
    int rank=0;
    for(int j=0;j<60 && rank<24;++j){
        int i=rank;
        while(i<24 && !(e[i]>>j&1))++i;
        if(i==24)continue;
        std::swap(e[i],e[rank]);
        for(int k=0;k<24;++k)if(k!=rank && (e[k]>>j&1))e[k]^=e[rank];
        ++rank;
    }
    assert(rank==24);return e;
}
static E60 step(E60 e, W v){
    auto m=translates(v);
    for(auto &r:e){W y=r;for(auto x:m)if(wt60(y&x)&1)r^=x;}
    return reduced(e);
}
static W plane(W x){
    W y=0;
    for(int j=0;j<12;++j){
        int a=(x>>(5*j))&31;
        assert(!(pc(a)&1));
        for(int i=0;i<4;++i)y|=W((a>>i)&1)<<(16*i+j);
    }
    return y;
}
static W block5(int j,int k,int shift){
    W x=W((k==0)?30:(k==1?3:5))<<(5*j);
    for(int a=0;a<shift;++a)x=rho(x);
    return x;
}
static W random_move(std::mt19937_64& rng,int count){
    int pos[12];std::iota(pos,pos+12,0);
    for(int i=0;i<count;++i)std::swap(pos[i],pos[i+rng()%(12-i)]);
    W x=0;
    for(int i=0;i<count;){
        if(i==0 && count%2){
            for(;i<3;++i)x|=block5(pos[i],i,i?rng()%5:0);
        }else{
            int k=rng()%3;
            x|=block5(pos[i],k,i?rng()%5:0);++i;
            x|=block5(pos[i],k,rng()%5);++i;
        }
    }
    return x;
}
