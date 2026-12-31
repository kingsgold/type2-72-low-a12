// Cloud CPU fallback. Reuse the Gray-order host histogram from c5n, but evaluate
// the 66 signed frame corrections directly rather than scanning 4096 lifts.
#define main original_main
#include "glue.cu"
#undef main
#include "movable.h"
#include <chrono>
using Clock=std::chrono::steady_clock;
static Seed plain(const E60& e,int id,int pure){
    Seed s{};s.id=id;s.c=12;s.a12=pure;
    for(W t:e)s.basis.push_back(plane(t));return s;
}
struct Sweep {
    vector<Frame> q=frames();vector<PairSet> edges;
    int tested=0,pruned=0,retained=0,minimum=OUT,shortE=0,thirty=0,regular=0;
    vector<E60> targets;set<E60> seen;ofstream out{"motion"};
    Sweep(){assert(out && q.size()==104448);for(auto &x:q)edges.push_back(key(x));}
    void run(int parent,W v,const E60& e,int expected=-1,int pure0=-1){
        vector<U> hist=cpu_histogram(plain(e,parent,0));
        assert(hist[0]==1 && hist[12]%5==0);
        if(v){
            ++tested;
            if(hist[4] || hist[8])++shortE;
            else if(hist[12]==30){
                ++thirty;array<int,12> freq{};W x=0;
                for(unsigned i=1;i<(1u<<24);++i){
                    x^=e[__builtin_ctz(i)];if(wt60(x)!=12)continue;
                    for(int j=0;j<12;++j)freq[j]+=wt60((x>>(5*j))&31);
                }
                assert(accumulate(freq.begin(),freq.end(),0)==360);
                if(all_of(freq.begin(),freq.end(),[](int n){return n==30;})){
                    ++regular;
                    if(targets.size()<8 && seen.insert(e).second){targets.push_back(e);out<<"TARGET "<<parent<<' '<<v<<'\n';}
                }
            }
        }
        int delta[2048]={},base=0,lower=0;
        for(int t=0;t<2048;++t){
            int w=pc(t);if(w%2)continue;
            auto amount=[&](int x,int h){
                const U *a=hist.data()+16*x;
                if((h<=4 && a[4-h])||(h<=8 && a[8-h]))return OUT;
                return min(OUT,int(a[12-h]));
            };
            auto sum=[&](int h){return amount(t,h)+amount(t,12-h)+amount(4095^t,h)+amount(4095^t,12-h);};
            int a=sum(t==0?0:(w%4?6:4)),b=w%4?sum(2):a;
            delta[t]=b-a;base+=a;lower+=min(a,b);
        }
        int cutoff=v?306:LIM,best=OUT,index=-1;
        if(lower<=cutoff){
            for(int k=0;k<int(q.size());++k){
                int val=base;for(auto j:edges[k])val+=delta[j];
                if(val<best && val<=cutoff){index=k;best=val;}
            }
        }else if(v)++pruned;
        if(!v){assert(best==expected && int(hist[12])==pure0);out<<"CTRL "<<parent<<' '<<best<<' '<<pure0<<'\n';return;}
        if(best==OUT)return;
        assert(best>=lower && best%6==0 && index>=0);++retained;minimum=min(minimum,best);
        Frame qt=transpose(q[index]);out<<"MOVE "<<parent<<' '<<v<<' '<<index<<' '<<best<<' '<<lower;
        for(int j=0;j<11;++j)out<<' '<<(((qt[j]^qt[11])<<12)|(1<<j)|2048);
        out<<' '<<(4095<<12)<<'\n';
    }
};
int main(int argc,char **argv){
    assert(argc==6 && string(argv[2])=="motion");ifstream in(argv[1]);
    omp_set_num_threads(min(omp_get_max_threads(),8));
    const int limit=stoi(argv[3]),budget=stoi(argv[4]);mt19937_64 rng(stoull(argv[5]));
    Sweep gpu;vector<E60> parents;vector<int> pure;int i,mi,p;
    while(in>>i>>mi>>p){E60 e{};for(W& x:e)in>>x;assert(in && e==reduced(e) && i==int(parents.size()));
        parents.push_back(e);pure.push_back(p);gpu.run(i,0,e,mi,p);}
    assert(!parents.empty());cerr<<"FRAME_RECOVERY "<<parents.size()<<endl;
    auto start=Clock::now();auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    for(int seq=0;gpu.tested<limit && elapsed()<budget;++seq){
        int j=seq%parents.size();int k=2+rng()%8;if(rng()%3==0)k=3;
        W v=random_move(rng,k);auto e=step(parents[j],v);if(e==parents[j])continue;
        if(gpu.tested<48)assert(step(e,v)==parents[j]);gpu.run(j,v,e);
        if(!(gpu.tested%512))cerr<<"FRAME_PROGRESS "<<gpu.tested<<' '<<gpu.pruned<<' '<<gpu.retained<<' '<<gpu.minimum<<' '<<elapsed()<<endl;
    }
    gpu.out<<"PROFILE "<<gpu.shortE<<' '<<gpu.thirty<<' '<<gpu.regular<<' '<<gpu.targets.size()<<'\n';
    gpu.out<<"TOTAL "<<gpu.tested<<' '<<gpu.pruned<<' '<<gpu.retained<<' '<<gpu.minimum<<' '<<elapsed()<<'\n';gpu.out.flush();
    ofstream full("rank12");assert(full);Bank<12,12> b;vector<array<H,11>> ignored;make12(ignored,b.rows,1);
    for(size_t k=0;k<=gpu.targets.size();++k){
        auto s=plain(k?gpu.targets[k-1]:parents[0],k,k?30:pure[0]);auto costs=cost_of(s);b.run(s,costs.data(),full);
    }
    full.flush();assert(full);cerr<<"FRAME_FULL_BANKS "<<gpu.targets.size()<<endl;return 0;
}
