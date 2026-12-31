// Two binary G24 components. Each fixed-part swap is a binary rank-one move
// on the 72 coordinates (transvection supported on two whole triples).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using B=array<unsigned,12>;
constexpr unsigned ALL=(1u<<24)-1;
using Perm=array<int,24>;
struct Hit {int id,mode,seq,score; B f;};
vector<unsigned char> cost(1<<23);
void prepare(B g){
    vector<unsigned> oct;
    fill(cost.begin(),cost.end(),0);
    unsigned w=0;
    for(int i=1;i<4096;i++){
        w^=g[countr_zero(unsigned(i))];
        assert(popcount(w)>=8);
        if(popcount(w)==8)oct.push_back(w);
        if(popcount(w)==12&&w<(1<<23))cost[w]=6;
    }
    assert(oct.size()==759);
    auto idx=[](unsigned t){return min(t,ALL^t);};
    for(unsigned a:oct){
        cost[idx(a)]=255;
        for(unsigned i=a;i;i&=i-1)for(unsigned j=ALL^a;j;j&=j-1){
            auto &v=cost[idx(a^(i&-i)^(j&-j))];assert(!v);v=3;
        }
        for(unsigned b:oct)if(a<b&&popcount(a|b)==12)cost[idx(a|b)]+=2;
    }
    assert(count(cost.begin(),cost.end(),12)==17710);
    assert(count(cost.begin(),cost.end(),6)==1288);
}
B normal(B b){
    auto last=find_if(b.begin(),b.end(),[](auto x){return x>>23;});
    assert(last!=b.end());swap(*last,b[11]);
    for(int k=0;k<11;k++)if(b[k]>>23)b[k]^=b.back();
    return b;
}
int score(B b){
    b=normal(b);
    unsigned lo[64]={},hi[32]={};
    for(int k=1;k<64;++k)lo[k]=lo[k&(k-1)]^b[countr_zero(unsigned(k))];
    for(int k=1;k<32;++k)hi[k]=hi[k&(k-1)]^b[6+countr_zero(unsigned(k))];
    int s=0;for(unsigned h:hi){
        for(unsigned x:lo){unsigned u=cost[h^x];s+=u+(u==255?4:0);}
        if(s>258)return 259;
    }
    assert(s%6==0);return s;
}
B permute(B b,const Perm& p){
    for(unsigned &x:b){
        unsigned y=0;
        for(unsigned z=x;z;z&=z-1)y|=1u<<p[countr_zero(z)];
        x=y;
    }
    return b;
}
int main(int argc,char**argv){
    assert(argc==4);ifstream in(argv[1]);ofstream out(argv[2]);int nr=stoi(argv[3]);
    assert(in&&out&&nr>=0);
    Perm id;iota(id.begin(),id.end(),0);
    vector<Perm> moves;
    for(int a=0;a<24;++a)for(int b=a+1;b<24;++b){
        Perm p=id;swap(p[a],p[b]);moves.push_back(p);
        for(int c=a+1;c<24;++c)if(c!=b)for(int d=c+1;d<24;++d)if(d!=b){
            Perm q=p;swap(q[c],q[d]);moves.push_back(q);
        }
    }
    assert(moves.size()==276+3*10626);
    int source,prev,npar=0;B b,g,old{};
    map<int,vector<Perm>> sym;int who;ifstream ci("commute.in");assert(ci);
    while(ci>>who){Perm v;for(int& a:v)ci>>a;assert(ci);sym[who].push_back(v);}
    while(in>>source>>prev){
        for(auto &r:b)in>>r;for(auto &r:g)in>>r;assert(in);
        if(g!=old){prepare(g);old=g;}
        assert(score(b)==prev);
        for(int mode=0;mode<=1+int(sym[source].size());++mode){
            if(mode==1&&(npar!=0||nr==0))continue;
            vector<vector<vector<int>>> cyc;
            if(mode>=2){
                auto u=sym[source][mode-2];int used=0;
                map<int,vector<vector<int>>> parts;
                for(int j:id)if(!(used>>j&1)){
                    vector<int> c;int k=j;
                    do{c.push_back(k);used|=1<<k;k=u[k];}while(k!=j);
                    parts[c.size()].push_back(c);
                }
                for(auto& part:parts)cyc.push_back(part.second);
            }
            int n=mode>=2?120000:mode?nr:int(moves.size());
            vector<vector<Hit>> hits(4);
            #pragma omp parallel num_threads(4)
            {
                int t=omp_get_thread_num();mt19937_64 rng(720012+t);
                #pragma omp for schedule(static)
                for(int k=0;k<n;++k){
                    Perm q;
                    if(mode>=2){
                        for(auto& part:cyc){
                            Perm ix=id;
                            for(int j=int(part.size())-1;j>0;--j)swap(ix[j],ix[rng()%(j+1)]);
                            int len=part[0].size();
                            for(int j=0;j<int(part.size());++j){
                                int r=rng()%len;
                                for(int l=0;l<len;++l)q[part[j][l]]=part[ix[j]][(l+r)%len];
                            }
                        }
                        if(k<64){
                            auto u=sym.at(source)[mode-2];
                            for(int j:id)assert(q[u[j]]==u[q[j]]);
                        }
                    }else if(mode){
                        q=id;
                        for(int i=23;i>0;--i)swap(q[i],q[rng()%(i+1)]);
                    } else q=moves[k];
                    B r=permute(b,q);int s=score(r);
                    if(s<=258)hits[t].push_back({source,mode,k,s,r});
                }
            }
            map<int,int> hist;
            for(auto &chunk:hits)for(auto& h:chunk){
                ++hist[h.score];out<<"HIT "<<source<<' '<<mode<<' '<<h.seq<<' '<<h.score;
                for(unsigned v:h.f)out<<' '<<v;out<<'\n';
            }
            out<<"BIN "<<source<<' '<<mode<<' '<<n<<' '<<prev;
            for(auto [s,count]:hist)out<<' '<<s<<':'<<count;
            out<<endl;
        }
        ++npar;
    }
    assert(npar>0&&in.eof());cerr<<"NEIGHBOR "<<npar<<" x "<<moves.size()<<" + "<<nr<<endl;
}
