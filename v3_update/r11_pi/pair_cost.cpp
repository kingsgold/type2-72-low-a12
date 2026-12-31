// CPU cross-check on the rank-11 projection, independent of the CUDA frame scan.
// Walk actual 60-bit E words. Enumerate possible t by recursively flipping the
// preferred choice; only weights <= 12 are needed. All counts and costs integral.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <algorithm>
using Word=std::uint64_t;
using Row=std::array<int,13>;
using Hist=std::array<Row,4096>;
static void add(Hist& a, unsigned t, unsigned weight, unsigned options, unsigned twos, unsigned fours){
    if(!(weight&1))++a[t][weight];
    while(options){
        unsigned j=options&-options; options^=j;
        unsigned next=weight+((twos&j)?1:((fours&j)?3:5));
        if(next<=12)add(a,t^j,next,options,twos,fours);
    }
}
static int amount(const Row &r,int h){
    if((h<=4 && r[4-h]) || (h<=8 && r[8-h]))return 337;
    return std::min(337,r[12-h]);
}
int main(){
    constexpr Word mask=0x084210842108421ULL;
    std::array<Word,24> e{};unsigned id;
    while(std::cin>>id){
        for(auto &r:e)if(!(std::cin>>r) || (r>>60))return 2;
        Hist a{};Word x=0;
        for(unsigned i=0;i<(1UL<<24);++i){
            if(i)x^=e[std::countr_zero(i)];
            Word one=(x&mask)+((x>>1)&mask)+((x>>2)&mask)+((x>>3)&mask)+((x>>4)&mask);
            Word b=(one>>1)&mask,d=(one>>2)&mask;
            unsigned low=2*std::popcount(b)+std::popcount(d);
            if(low>12)continue;
            unsigned twos=0,fours=0;
            for(int j=0;j<12;++j){twos|=((b>>(5*j))&1)<<j;fours|=((d>>(5*j))&1)<<j;}
            add(a,fours,low,4095,twos,fours);
        }
        if(a[0][0]!=1)return 3;
        int base=0;std::array<int,528> delta{};int k=0;
        for(int t=0;t<2048;++t){
            int w=std::popcount(unsigned(t));if(w%2)continue;
            auto sum=[&](int h){return amount(a[t],h)+amount(a[t],12-h)+amount(a[t^4095],h)+amount(a[t^4095],12-h);};
            int regular=sum(t==0?0:(w%4==0?4:6));base+=regular;
            if(w%4==2)delta[k++]=sum(2)-regular;
        }
        if(k!=528)return 4;
        std::cout<<id<<' '<<base<<' '<<a[0][12]<<' '<<a[4095][12];
        for(auto y:delta)std::cout<<' '<<y;
        std::cout<<'\n';
    }
    return 0;
}
