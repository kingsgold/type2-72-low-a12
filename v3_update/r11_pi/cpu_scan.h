// Colab high-RAM fallback only. Same projected banks, binary combination order.
#include <omp.h>
static vector<U> cpu_histogram(const Seed& s){
    const int c=s.c;
    vector<U> hist(16<<c);
    #pragma omp parallel
    {
        vector<U> h(16<<c);
        #pragma omp for schedule(static)
        for(int upper=0;upper<1<<(2*c-12);++upper){
            W v=0;
            for(U m=upper;m;m^=lo(m))v^=s.basis[12+__builtin_ctz(m)];
            for(U j=0;j<4096;++j){
                if(j)v^=s.basis[__builtin_ctz(j)];
                U a=v&65535,b=(v>>16)&65535,d=(v>>32)&65535,e=v>>48;
                U four=(a&b&d)|(a&b&e)|(a&d&e)|(b&d&e);
                U two=(a|b|d|e)&~four;
                int base=pc(four)+2*pc(two);
                if(base>12)continue;
                for(U t=0;t<1u<<c;){
                    int val=base+5*pc(t)-4*pc(t&two)-2*pc(t&four);
                    if(val<=12){++h[16*(t^four)+val];++t;}
                    else t+=lo(t);
                }
            }
        }
        #pragma omp critical
        {for(size_t t=0;t<h.size();++t)hist[t]+=h[t];}
    }
    return hist;
}

template<int C,int R> static void cpu_scan(const vector<array<H,R>>& rows,const H *cost,vector<H>& out){
    constexpr int M=1<<(R/2),N=(1<<R)/M;
    #pragma omp parallel for schedule(dynamic,256)
    for(int i=0;i<int(rows.size());++i){
        U basis[R],l[M]={},h[N]={};
        for(int j=0;j<R;++j){
            U v=rows[i][j];
            basis[j]=C==14?v:((v<<12)|(1<<j)|(R==11?2048:0));
        }
        for(int j=1;j<M;++j)l[j]=l[j^lo(j)]^basis[__builtin_ctz(j)];
        for(int j=1;j<N;++j)h[j]=h[j^lo(j)]^basis[R/2+__builtin_ctz(j)];
        U count=0;
        for(int j=0;j<N && count<=LIM;++j){
            U sum=0;
            for(int k=0;k<M;++k){
                U x=l[k]^h[j],idx=(x&((1u<<C)-1))*16, wt=pc(x>>C);
                sum+=cost[idx+wt];
                if(R==11)sum+=cost[idx+12-wt];
            }
            count+=sum;
        }
        out[i]=min(count,U(OUT));
    }
}
