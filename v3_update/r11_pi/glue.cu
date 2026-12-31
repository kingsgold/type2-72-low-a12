// C5 constituents, projection-level gluing. No unsigned score wraparound.
#ifdef __CUDACC__
#include <cuda_runtime.h>
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using W=unsigned long long;
using H=unsigned short;
using Frame=array<H,12>;
using PairSet=array<H,66>;
using F16=array<H,8>;
const int LIM=336, OUT=LIM+1, ONE=4095;
static inline int pc(U x){return __builtin_popcount(x);}
static inline U lo(U x){return x&(-x);}
#ifdef __CUDACC__
#define CU(call) do{cudaError_t err=(call);if(err!=cudaSuccess){cerr<<__LINE__<<": "<<cudaGetErrorString(err)<<endl;exit(2);}}while(0)
template<class T> T *device(size_t count){T *p;CU(cudaMalloc(&p,count*sizeof(T)));return p;}

// E has even weight in each 5-cycle. Four planes suffice: the fifth bit is parity.
// For each E-word, descend only into subsets whose exact integer cost can still be <=12.
__global__ void slice(const W *chunks,int c,U *hist){
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    W x=chunks[i&1023]^chunks[1024+((i>>10)&1023)]^chunks[2048+(i>>20)];
    U a=x&65535,b=(x>>16)&65535,d=(x>>32)&65535,e=x>>48;
    U four=((a&b)&(d|e)) | ((d&e)&(a|b));
    U two=(a|b|d|e)^four;
    int base=__popc(four)+2*__popc(two);
    if(base>12)return;
    for(U s=0;s<(1u<<c);){
        int weight=base+__popc(s&two)+3*__popc(s&four)+5*__popc(s&~(two|four));
        if(weight<=12){atomicAdd(&hist[((s^four)<<4)+weight],1U);++s;}
        else s=(s|(s-1))+1; // all skipped masks contain s
    }
}

// The lookup is capped only after testing A4 and A8, in 32-bit arithmetic.
// Entries with score > LIM and invalid entries both map to OUT (not an exact minimum).
template<int C,int R> __global__ void scan(const H *rows,int n,const H *cost,H *out){
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=n)return;
    U g[R];
    #pragma unroll
    for(int j=0;j<R;++j){
        U v=rows[i*R+j];
        if(C==14) g[j]=v;
        else if(R==11)g[j]=(U(v)<<12) | (1u<<j) | 2048;
        else g[j]=(U(v)<<12) | (1u<<j);
    }
    U x=0,sum=0;
    for(int k=0;k<(1<<R);++k){
        if(k){
            int z=__ffs(k)-1;
            #pragma unroll
            for(int j=0;j<R;++j) if(z==j)x^=g[j];
        }
        U t=x&((1u<<C)-1), h=__popc(x>>C);
        sum+=cost[(t<<4)+h];
        if(R==11) sum+=cost[(t<<4)+12-h];
        if(sum>LIM){sum=OUT;break;}
    }
    out[i]=sum;
}
#endif

// Pairs in the fixed-coordinate frame, modulo complements, give an exact key.
// BFS by adjacent swaps and a weight-six transvection. No digest equality as a proof.
struct KeyHash{size_t operator()(const PairSet& a) const{
    size_t h=1;for(U x:a)h=(h^x)*1099511628211ULL;return h;
}};
static PairSet key(const Frame &q){
    PairSet k{}; int m=0;
    for(int i=0;i<12;++i)for(int j=0;j<i;++j){U t=q[i]^q[j];k[m++]=min(t,t^4095u);}
    sort(k.begin(),k.end());return k;
}
static Frame transpose(const Frame &q){
    Frame t{};for(int i=0;i<12;++i)for(int j=0;j<12;++j)t[i]|=((q[j]>>i)&1u)<<j;return t;
}
static vector<Frame> frames(){
    Frame id{};for(int j=0;j<12;++j)id[j]=1<<j;
    vector<Frame> v{id}; unordered_set<PairSet,KeyHash> seen{key(id)};
    for(size_t i=0;i<v.size();++i){
        for(int j=0;j<12;++j){
            Frame q=v[i]; U m=j==11 ? 63u : 3u<<j;
            for(auto &x:q) if(pc(x&m)&1)x^=m;
            if(seen.insert(key(q)).second)v.push_back(q);
        }
    }
    return v;
}
static void make12(vector<array<H,11>>& hyper,vector<Frame>& full,int layers){
    auto cosets=frames();
    cerr<<"FRAME_COUNT "<<cosets.size()<<endl;
    for(auto q:cosets){
        Frame qt=transpose(q); // map cycle coordinates to the fixed part
        array<H,11> r{};for(int j=0;j<11;++j)r[j]=qt[j]^qt[11];
        hyper.push_back(r);
        H image[2048]={};
        for(int w=0;w<2048;++w){
            if(w)image[w]=image[w^lo(w)]^qt[__builtin_ctz(w)];
            if(pc(w)&1)continue;
            Frame a{};int j=0; U bump=(pc(w)>>1)&1;
            for(;j<12;++j){
                U y=qt[j]^image[w]^((bump^((w>>j)&1))?0:ONE);
                // One activated cycle has binary weight 5. Reject forced weight 8.
                if(pc(y)<7)break;
                a[j]=y;
            }
            if(j==12){
                full.push_back(a);
                if(!layers){for(auto &u:a)if(pc(u&3)==1)u^=3;full.push_back(a);}
            }
        }
    }
    cerr<<"PROJECTED_12 "<<hyper.size()<<" "<<full.size()<<endl;
}

static void matching(U free,int i,F16 &r,U glue,vector<F16>& out,int layers){
    if(!free){
        U x=r[0],a=0,b=0;
        for(int j=0;j<8;++j){
            U p=r[j];if(p&16384)a=p^16384;if(p&32768)b=p^32768;
        }
        if(layers && a!=32768 && a>b)return;
        F16 t{};for(int j=0;j<7;++j)t[j]=r[j+1]^x;
        t[7]=glue;out.push_back(t);
        if(!layers || a!=32768){t[7]^=x;out.push_back(t);}
        return;
    }
    U a=lo(free);free^=a;
    for(U s=free;s;s^=lo(s)){
        U b=lo(s); r[i]=a|b; matching(free^b,i+1,r,glue|a,out,layers);
    }
}
static void make14(vector<F16>& out,int layers){
    F16 r{};matching(65535,0,r,0,out,layers);cerr<<"D16 "<<out.size()<<endl;
    // 30 copies of the affine planes on eight labels: all permutations of a fixed frame.
    using Four=array<H,4>;
    map<array<H,16>,Four> aff;
    array<int,8> p{};iota(p.begin(),p.end(),0);
    do{
        Four g{255,0,0,0};
        for(int k=0;k<8;++k)for(int j=0;j<3;++j) if((k>>j)&1)g[j+1]|=1<<p[k];
        array<H,16> all{};
        for(U k=1;k<16;++k)all[k]=all[k^lo(k)]^g[__builtin_ctz(k)];
        sort(all.begin(),all.end());aff.emplace(all,g);
    }while(next_permutation(p.begin(),p.end()));
    assert(aff.size()==30);
    auto block=[&](U mask){
        vector<Four> v;U pt[8];for(int i=0;i<8;++i){pt[i]=lo(mask);mask^=pt[i];}
        for(auto &entry:aff){
            if(layers && pt[6]==16384){auto k=entry.first;
                for(auto &u:k)if(pc(u&192)==1)u^=192;
                sort(k.begin(),k.end());if(k<entry.first)continue;
            }
            Four t{};for(int j=0;j<4;++j)for(int i=0;i<8;++i)if((entry.second[j]>>i)&1)t[j]|=pt[i];
            v.push_back(t);
        }
        return v;
    };
    for(U m=1;m<65536;m+=2)if(pc(m)==8 && (!layers || (m>>14)!=2)){
        auto a=block(m), b=block(65535^m);
        for(auto &l:a)for(auto &h:b){F16 g{};copy(l.begin(),l.end(),g.begin());copy(h.begin(),h.end(),g.begin()+4);out.push_back(g);}
    }
    cerr<<"PROJECTED_14 "<<out.size()<<endl;
}

struct Seed{int id,c,a12;vector<W> basis;vector<U> f;};
#ifndef __CUDACC__
#include "cpu_scan.h"
#endif
static vector<H> cost_of(const Seed &s){
#ifdef __CUDACC__
    vector<W> chunks(3072);
    for(int j=0;j<3;++j)for(U k=1;k<1024;++k){
        int i=10*j+__builtin_ctz(k);
        chunks[1024*j+k]=chunks[1024*j+(k^lo(k))]^(i<int(s.basis.size())?s.basis[i]:0);
    }
    W *g=device<W>(chunks.size());U *d=device<U>(16<<s.c);
    CU(cudaMemcpy(g,chunks.data(),chunks.size()*sizeof(W),cudaMemcpyHostToDevice));
    vector<U> hist(16<<s.c);CU(cudaMemset(d,0,hist.size()*sizeof(U)));
    slice<<<1<<(2*s.c-8),256>>>(g,s.c,d);CU(cudaGetLastError());
    CU(cudaMemcpy(hist.data(),d,hist.size()*sizeof(U),cudaMemcpyDeviceToHost));CU(cudaFree(d));CU(cudaFree(g));
#else
    vector<U> hist=cpu_histogram(s);
#endif
    // E=0,t=0 has moved weight zero, but its fixed-point complement has weight 12.
    // Only (t,h,weight)=(0,0,0) is trivial; freq(4/8/12) already excludes it.
    assert(hist[0]==1);
    vector<H> cost(hist.size(),OUT);
    for(int t=0;t<1<<s.c;++t)for(int h=0;h<=12;++h){
        auto freq=[&](int w){return w<h?0u:hist[16*t+w-h];};
        if(freq(4)==0 && freq(8)==0)cost[16*t+h]=min(U(OUT),freq(12));
    }
    if(s.c==12)assert(cost[12]==1 && cost[4]==OUT && cost[8]==OUT);
    U check=0;vector<U> a(1<<s.f.size());
    for(U i=0;i<a.size();++i){if(i)a[i]=a[i^lo(i)]^s.f[__builtin_ctz(i)];
        U x=a[i];check+=cost[16*(x&((1u<<s.c)-1))+pc(x>>s.c)];}
    if(check!=U(s.a12)){cerr<<"POSITIVE_MISMATCH "<<s.id<<" "<<check<<" "<<s.a12<<endl;exit(3);}
    return cost;
}

template<int C,int R> struct Bank{
    vector<array<H,R>> rows; H *d=nullptr,*result=nullptr;
    void upload(){
        assert(!rows.empty());
#ifdef __CUDACC__
        d=device<H>(rows.size()*R);result=device<H>(rows.size());
        CU(cudaMemcpy(d,rows.data(),rows.size()*sizeof(rows[0]),cudaMemcpyHostToDevice));
#endif
    }
    void run(const Seed &s,const H *cost,ostream &out){
        vector<H> a(rows.size());
#ifdef __CUDACC__
        scan<C,R><<<(a.size()+127)/128,128>>>(d,a.size(),cost,result);CU(cudaGetLastError());
        CU(cudaMemcpy(a.data(),result,a.size()*sizeof(H),cudaMemcpyDeviceToHost));
#else
        cpu_scan<C,R>(rows,cost,a);
#endif
        array<int,OUT+1> cnt{};
        for(size_t i=0;i<a.size();++i){
            H x=a[i];
            if(x>OUT || (x!=OUT && x%6)){cerr<<"BIN_MISMATCH "<<s.id<<' '<<R<<' '<<i<<' '<<x<<endl;exit(4);}
            ++cnt[x];
        }
        int best=*min_element(a.begin(),a.end());
        out<<"BIN "<<s.id<<' '<<R<<' '<<a.size()<<' '<<best;
        for(int i=0;i<=OUT;i++)if(cnt[i])out<<' '<<i<<':'<<cnt[i];out<<'\n';
        // Deterministic stratified saves; the bin counts are NOT counts of equivalence classes.
        array<int,OUT+1> left{},step{};
        for(int x=0;x<=LIM;x++)step[x]=max(1,(cnt[x]+(x<=210?95:x<=264?31:5))/(x<=210?96:x<=264?32:6));
        for(size_t i=0;i<a.size();++i){
            H x=a[i];if(x==OUT || (left[x]++%step[x]))continue;
            out<<"HIT "<<s.id<<' '<<R<<' '<<i<<' '<<x;
            for(int j=0;j<R;++j){U u=rows[i][j];
                if(C==12)u=(u<<12) | (1<<j) | (R==11?2048:0);
                out<<' '<<u;
            }
            if(R==11)out<<' '<<(ONE<<12);out<<'\n';
        }
    }
};
int main(int argc,char **argv){
    if(argc!=5 || string(argv[3])!="--sym-layers")return 2;
    int layers=stoi(argv[4]);assert(layers==0||layers==1);
    ifstream in(argv[1]);ofstream out(argv[2]);assert(in && out);
    vector<Seed> seeds;Seed s{};
    while(in>>s.id>>s.c>>s.a12){
        s.basis.resize(2*s.c);s.f.resize(36-2*s.c);
        for(auto &x:s.basis)in>>x;for(auto &x:s.f)in>>x;assert(in);seeds.push_back(s);
    }
    assert(!seeds.empty());
    Bank<14,8> b14;Bank<12,11> b11;Bank<12,12> b12;
    make14(b14.rows,layers);b14.upload();
    make12(b11.rows,b12.rows,layers);b11.upload();b12.upload();
    int done=0;
    for(auto &v:seeds){
        vector<H> cost=cost_of(v);
#ifdef __CUDACC__
        H *d=device<H>(cost.size());
        CU(cudaMemcpy(d,cost.data(),cost.size()*sizeof(H),cudaMemcpyHostToDevice));
#else
        H *d=cost.data();
#endif
        out<<"RECOVER "<<v.id<<' '<<v.a12<<' '<<cost[0]<<' '<<cost[16*((1<<v.c)-1)]<<'\n';
        if(v.c==14)b14.run(v,d,out);else{b11.run(v,d,out);b12.run(v,d,out);}
#ifdef __CUDACC__
        CU(cudaFree(d));
#endif
        out.flush();
        if(++done%10==0 || done==int(seeds.size()))cerr<<"SLICES "<<done<<"/"<<seeds.size()<<endl;
    }
#ifdef __CUDACC__
    CU(cudaDeviceReset());
#endif
    return 0;
}
