// Retain the r11 labelled projection generator. The score order here uses
// inverse images of fixed singletons, pairs and triples for full rank.
#include <bits/stdc++.h>
#define main previous_main
#include "../r11_pi/glue.cu"
#undef main
static constexpr int LIMIT=270, INF=271;
struct Test {int t;H value[13];};
struct Tab {
    H a[4][4096]{};
    H cost[4096][13]{};
    vector<Test> tail;
    int base;
    int delta[2048]{};
    Tab(const vector<U>& hist){
        assert(hist[0]==1);
        for(int t=0;t<4096;++t){
            bool any=false;
            for(int h=0;h<=12;++h){
                auto get=[&](int k){return k<h?0u:hist[16*t+k-h];};
                H v=get(4)||get(8)?INF:min(get(12),U(INF));
                cost[t][h]=v;
                if(h<4)a[h][t]=v;
                else if((h+pc(t))%4==0 && v && t && t!=4095)any=true;
            }
            if(any){Test e{};e.t=t;copy_n(cost[t],13,e.value);tail.push_back(e);}
        }
        base=0;
        for(int t=0;t<2048;++t)if(pc(t)%2==0){
            auto val=[&](int h){return cost[t][h]+cost[t][12-h]+cost[4095^t][h]+cost[4095^t][12-h];};
            int v=val(!t?0:pc(t)%4?6:4);base+=v;
            if(pc(t)%4==2)delta[t]=val(2)-v;
        }
    }
    int full(const Frame& q,const Frame& f)const{
        int s=a[0][0]+cost[4095][12];
        for(int i=0;i<12;++i)s+=a[1][q[i]];
        if(s>LIMIT)return INF;
        for(int i=1;i<12;++i)for(int j=0;j<i;++j)s+=a[2][q[i]^q[j]];
        if(s>LIMIT)return INF;
        for(int i=2;i<12;++i){
            for(int j=1;j<i;++j){
                int u=q[i]^q[j];for(int k=0;k<j;++k)s+=a[3][u^q[k]];
            }
            if(i>=8&&s>LIMIT)return INF;
        }
        int x[64]={},y[64]={};
        for(int i=1;i<64;++i){int j=i&(i-1),k=__builtin_ctz(i);x[i]=x[j]^f[k];y[i]=y[j]^f[k+6];}
        for(auto& e:tail){
            int h=pc(x[e.t&63]^y[e.t>>6]);
            if(h>=4)s+=e.value[h];
            if(s>LIMIT)return INF;
        }
        return s;
    }
    int slow(const Frame& f,int rank)const{
        int s=0,t=0;
        for(int i=0;i<1<<rank;++i){
            if(i)t^=f[__builtin_ctz(i)];
            int y=i^(i>>1),h=pc(t);
            if(rank==11)y+=2048*(pc(y)%2);
            s+=cost[y][h];if(rank==11)s+=cost[y][12-h];
        }
        return min(s,INF);
    }
};
static W plane(W x){
    W r=0;
    for(int j=0;j<12;++j)for(int b=0;b<4;++b)r|=((x>>(5*j+b))&1)<<(j+16*b);
    return r;
}
static vector<U> histogram(const array<W,24>& e){
    Seed s{};s.c=12;for(auto x:e)s.basis.push_back(plane(x));return cpu_histogram(s);
}
int main(int argc,char**argv){
    assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
    vector<Frame> full,inv,hyper;vector<PairSet> pairs;
    vector<array<H,11>> small;make12(small,full,1);
    assert(full.size()==4328052 && small.size()==104448);
    for(auto q:full)inv.push_back(transpose(q));
    for(auto r:small){
        Frame qt{};copy_n(r.begin(),11,qt.begin());hyper.push_back(qt);
        PairSet a{};int k=0;
        for(int i=0;i<12;++i)for(int j=0;j<i;++j){
            int t=0;for(int l=0;l<11;++l)t|=(((r[l]>>i)^(r[l]>>j))&1)<<l;
            if(pc(t)%2)t^=2048;
            a[k++]=min(t,t^4095);
        }
        pairs.push_back(a);
    }
    int i,j,orbit,num=0;array<W,24> e{};
    while(in>>i>>j>>orbit){
        for(auto &x:e)in>>x;assert(in);
        auto hist=histogram(e);
        out<<"E "<<num<<" "<<i<<" "<<j<<" "<<orbit<<" "<<hist[4]<<" "<<hist[8]<<" "<<hist[12]<<'\n';
        if(hist[4]||hist[8]||hist[12]>LIMIT){++num;continue;}
        Tab table(hist);
        for(int rank:{11,12}){
            auto& f=rank==11?hyper:full;
            vector<H> scores(f.size(),INF);
            int minimum=table.base;
            for(int x:table.delta)minimum+=min(0,x);
            if(rank==12 || minimum<=LIMIT){
                #pragma omp parallel for schedule(static)
                for(int z=0;z<int(f.size());++z){
                    int s=0;
                    if(rank==12)s=table.full(inv[z],f[z]);
                    else {s=table.base;for(auto p:pairs[z])s+=table.delta[p];s=min(s,INF);}
                    assert(s>=0&&(s==INF||s%6==0));
                    scores[z]=s;
                }
            }
            array<int,INF+1> counts{},seen{};
            for(H s:scores)++counts[s];
            out<<"BIN "<<num<<' '<<rank<<' '<<scores.size()<<' '<<*min_element(scores.begin(),scores.end());
            for(int s=0;s<=INF;++s)if(counts[s])out<<' '<<s<<':'<<counts[s];out<<'\n';
            for(int z=0;z<int(f.size());++z){
                int s=scores[z];
                if(z%27071==0)assert(s==table.slow(f[z],rank));
                if(s==INF || seen[s]++ % max(1,(counts[s]+31)/32))continue;
                assert(s==table.slow(f[z],rank));
                out<<"HIT "<<num<<' '<<rank<<' '<<z<<' '<<s;
                for(int l=0;l<rank;++l)out<<' '<<((f[z][l]<<12) | (1<<l) | (rank==11?2048:0));
                if(rank==11)out<<' '<<(4095<<12);
                out<<'\n';
            }
        }
        if(num%10==0)cerr<<"BANK "<<num<<" pure "<<hist[12]<<" tail "<<table.tail.size()<<endl;
        out.flush();++num;
    }
    assert(in.eof()&&num>0);cerr<<"SWEPT "<<num<<endl;
}
