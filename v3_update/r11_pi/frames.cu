// New E constituents + exact rank-11 frame scoring. Share the frame generator only.
#define main baseline_main
#include "glue.cu"
#undef main
#include "movable.h"
using Clock=std::chrono::steady_clock;
constexpr int BS=48, FCOUNT=104448, SHIFT=17;
struct Sample{int parent; W v; E60 e; int expected;};

__global__ void all_slices(const W *chunks, U *hist, U *profile){
    U i=blockDim.x*blockIdx.x+threadIdx.x;
    U s=i>>24;i&=0xffffff;
    const W* g=chunks+768*s;
    W v=g[i&255]^g[256+((i>>8)&255)]^g[512+(i>>16)];
    U a=v&65535,b=(v>>16)&65535,d=(v>>32)&65535,e=v>>48;
    U four=((a&b)&(d|e)) | ((d&e)&(a|b));
    U two=(a|b|d|e)^four;
    U n4=__popc(four),n2=__popc(two);
    U base=n4+2*n2;
    if(base>12)return;
    // For an orthogonal full-rank lift below 66 the pure words must have
    // degree six at every moving point (total 30 in each cycle).
    if(2*n4+n2==6){
        for(U a=four|two;a;a&=a-1){
            unsigned j=__ffs(a)-1;
            atomicAdd(profile+14*s+j,(four&(1u<<j))?4u:2u);
        }
    }
    // Only even cycle supports enter the rank-11 bank.
    for(U t=0;t<4096;){
        U weight=base+__popc(t&two)+3*__popc(t&four)+5*__popc(t&~(two|four));
        if(weight<=12){
            if(!(weight&1))atomicAdd(&hist[(s<<16)+((t^four)<<4)+weight],1U);
            ++t;
        }else t+=t&(-t);
    }
}
__device__ int at(const U *counts,int h){
    if((h<=4 && counts[4-h]) || (h<=8 && counts[8-h]))return 337;
    return min(counts[12-h],337u);
}
__device__ int both(const U *counts,int h){return at(counts,h)+at(counts,12-h);}
// Baseline h=4/8 on the norm-zero classes and h=6/6 on norm-one classes.
// Exactly 66 norm-one classes come from a pair in the fixed frame: replace by 2/10.
__global__ void make_delta(const U *hist,int *delta,int *base,int *lower,U *profile){
    int s=blockIdx.y, t=blockIdx.x*blockDim.x+threadIdx.x;
    int w=__popc(t); if(w&1)return;
    const U *lo=hist+(s<<16)+(t<<4), *hi=hist+(s<<16)+((4095^t)<<4);
    if(!t){profile[14*s+12]=lo[12];profile[14*s+13]=lo[4]+lo[8];}
    int h=t==0 ? 0 : ((w&2)?6:4);
    int u=both(lo,h)+both(hi,h);
    int v=(w&2)?both(lo,2)+both(hi,2):u;
    delta[(s<<11)+t]=v-u;
    atomicAdd(base+s,u);atomicAdd(lower+s,min(u,v));
}
__global__ void minimize(const H *pairs,const int *delta,const int *base,const int *lower,U *best,int cutoff){
    U s=blockIdx.y; if(lower[s]>cutoff)return;
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    __shared__ int d[2048];
    for(int j=threadIdx.x;j<2048;j+=blockDim.x)d[j]=delta[(s<<11)+j];
    __syncthreads();
    if(i>=FCOUNT)return;
    int val=base[s];
    #pragma unroll 6
    for(int j=0;j<66;++j)val+=d[pairs[i+j*FCOUNT]];
    if(val<=cutoff)atomicMin(best+s,(U(val)<<SHIFT)|i);
}
struct Sweep{
    vector<Frame> q;H *pairs; W *d; U *hist,*best,*profile;int *delta,*base,*lower;
    long long tested=0,pruned=0,retained=0;int minimum=OUT;
    long long shortE=0,thirty=0,regular=0;set<E60> targets;vector<E60> queue12;
    Sweep(){
        q=frames();assert(q.size()==FCOUNT);
        vector<H> a(FCOUNT*66);
        for(int i=0;i<FCOUNT;++i){auto p=key(q[i]);for(int j=0;j<66;++j){assert(p[j]<2048 && pc(p[j])%4==2);a[i+j*FCOUNT]=p[j];}}
        pairs=device<H>(a.size());CU(cudaMemcpy(pairs,a.data(),a.size()*sizeof(H),cudaMemcpyHostToDevice));
        hist=device<U>(BS<<16);best=device<U>(BS);d=device<W>(BS*768);profile=device<U>(14*BS);
        delta=device<int>(BS<<11);base=device<int>(BS);lower=device<int>(BS);
    }
    void run(const vector<Sample>& chunk,ofstream &out,int cutoff){
        int n=chunk.size();if(!n)return;
        vector<W> packed(n*768);
        for(int s=0;s<n;++s){
            W p[24];for(int k=0;k<24;++k)p[k]=plane(chunk[s].e[k]);
            for(int j=0;j<3;++j){auto ptr=packed.data()+768*s+256*j;
                for(int k=1;k<256;++k)ptr[k]=ptr[k^lo(k)]^p[8*j+__builtin_ctz(k)];}
        }
        CU(cudaMemcpy(d,packed.data(),packed.size()*sizeof(W),cudaMemcpyHostToDevice));
        CU(cudaMemset(hist,0,(n<<16)*sizeof(U)));CU(cudaMemset(base,0,n*sizeof(int)));
        CU(cudaMemset(lower,0,n*sizeof(int)));CU(cudaMemset(best,255,n*sizeof(U)));
        CU(cudaMemset(profile,0,14*n*sizeof(U)));
        all_slices<<<n<<16,256>>>(d,hist,profile);CU(cudaGetLastError());
        make_delta<<<dim3(8,n),256>>>(hist,delta,base,lower,profile);CU(cudaGetLastError());
        minimize<<<dim3((FCOUNT+255)/256,n),256>>>(pairs,delta,base,lower,best,cutoff);CU(cudaGetLastError());
        U score[BS];int lb[BS];CU(cudaMemcpy(score,best,n*sizeof(U),cudaMemcpyDeviceToHost));CU(cudaMemcpy(lb,lower,n*sizeof(int),cudaMemcpyDeviceToHost));
        U stats[BS][14];CU(cudaMemcpy(stats,profile,14*n*sizeof(U),cudaMemcpyDeviceToHost));
        for(int s=0;s<n;++s){
            const Sample &x=chunk[s];bool positive=x.v==0;
            const U *freq=stats[s];U pure=freq[12];
            assert(pure%5==0 && accumulate(freq,freq+12,0u)==12*pure);
            int value=score[s]==~0u?OUT:int(score[s]>>SHIFT);
            if(positive && value!=x.expected){cerr<<"PARENT_MISMATCH "<<x.parent<<' '<<x.expected<<' '<<value<<endl;exit(6);}
            if(positive){assert(!freq[13]);out<<"CTRL "<<x.parent<<' '<<value<<' '<<pure<<'\n';continue;}
            ++tested;if(lb[s]>cutoff)++pruned;
            if(freq[13])++shortE;
            else if(pure==30){
                ++thirty;
                if(all_of(freq,freq+12,[](U u){return u==30;})){
                    ++regular;
                    if(targets.size()<128 && targets.insert(x.e).second){
                        queue12.push_back(x.e);out<<"TARGET "<<x.parent<<' '<<x.v<<'\n';
                    }
                }
            }
            if(value==OUT)continue;
            assert(value>=lb[s] && value%6==0);
            ++retained;minimum=min(minimum,value);
            U idx=score[s]&((1<<SHIFT)-1);assert(idx<FCOUNT);
            auto qt=transpose(q[idx]);
            out<<"MOVE "<<x.parent<<' '<<x.v<<' '<<idx<<' '<<value<<' '<<lb[s];
            for(int j=0;j<11;++j)out<<' '<<(((qt[j]^qt[11])<<12)|(1<<j)|2048);
            out<<' '<<(4095<<12)<<'\n';
        }
    }
};
int main(int argc,char **argv){
    assert(argc==6);ifstream in(argv[1]);ofstream out(argv[2]);assert(in && out);
    int limit=stoi(argv[3]),seconds=stoi(argv[4]);std::mt19937_64 rng(stoull(argv[5]));
    vector<Sample> seeds;Sample x{};int pure;vector<int> original;
    while(in>>x.parent>>x.expected>>pure){x.v=0;for(auto &r:x.e)in>>r;assert(in && x.e==reduced(x.e));seeds.push_back(x);original.push_back(pure);}
    assert(!seeds.empty());Sweep gpu;vector<Sample> chunk;
    for(auto &s:seeds){chunk.push_back(s);if(chunk.size()==BS){gpu.run(chunk,out,LIM);chunk.clear();}}
    gpu.run(chunk,out,LIM);chunk.clear();out.flush();cerr<<"FRAME_RECOVERY "<<seeds.size()<<endl;
    const auto start=Clock::now();int blocks=0;
    auto elapsed=[&](){return std::chrono::duration<double>(Clock::now()-start).count();};
    auto add=[&](const Sample &s,W v){
        E60 e=step(s.e,v);if(e==s.e)return;
        if(gpu.tested<50)assert(step(e,v)==s.e);
        chunk.push_back({s.parent,v,e,-1});
        if(chunk.size()==BS){gpu.run(chunk,out,306);chunk.clear();++blocks;
            if(!(blocks%128)){out.flush();cerr<<"FRAME_PROGRESS "<<gpu.tested<<' '<<gpu.pruned<<' '<<gpu.retained<<' '<<gpu.minimum<<' '<<elapsed()<<endl;}
        }
    };
    for(int j=0;j<12;++j)for(int i=0;i<j;++i)for(int k=1;k<=2;++k)for(int l=0;l<5;++l){
        if(elapsed()>=seconds || gpu.tested>=limit)break;
        for(auto &s:seeds)add(s,block5(i,k,0)|block5(j,k,l));
    }
    for(int i=0;gpu.tested<limit && elapsed()<seconds;++i){
        auto &s=seeds[i%seeds.size()];
        int k=3+(rng()%7);if(rng()%2)k=3;
        add(s,random_move(rng,k));
    }
    gpu.run(chunk,out,306);
    out<<"PROFILE "<<gpu.shortE<<' '<<gpu.thirty<<' '<<gpu.regular<<' '<<gpu.targets.size()<<'\n';
    out<<"TOTAL "<<gpu.tested<<' '<<gpu.pruned<<' '<<gpu.retained<<' '<<gpu.minimum<<' '<<elapsed()<<'\n';
    // Exact full-rank replay: compare a known control bank, then score the
    // first 128 distinct reduced bases that survived the independent filter.
    out.flush();ofstream full("rank12");assert(full);
    Bank<12,12> bank;vector<array<H,11>> ignored;make12(ignored,bank.rows,1);bank.upload();
    auto scan12=[&](const E60& e,int id,int expected){
        Seed s{};s.c=12;s.id=id;s.a12=expected;
        for(auto word:e)s.basis.push_back(plane(word));
        // An empty projection calibrates cost[0] against pure A12(E).
        auto cost=cost_of(s);H *d=device<H>(cost.size());
        CU(cudaMemcpy(d,cost.data(),cost.size()*sizeof(H),cudaMemcpyHostToDevice));
        bank.run(s,d,full);CU(cudaFree(d));
    };
    scan12(seeds.front().e,0,original.front());
    for(size_t i=0;i<gpu.queue12.size();++i)scan12(gpu.queue12[i],int(i+1),30);
    full.flush();cerr<<"FRAME_FULL_BANKS "<<gpu.queue12.size()<<endl;
    CU(cudaDeviceReset());return 0;
}
