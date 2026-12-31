// Projective constituents on four triples of five-cycles.
// Arithmetic is in GF(2)[x]/(x^4+x^3+x^2+x+1).
#include <bits/stdc++.h>
using namespace std;
using V=array<int,4>;
using S=vector<V>;
using W=uint64_t;
int M[16][16],invf[16],root3;
int pw(int a,int n){int r=1;while(n--)r=M[r][a];return r;}
S reduced(S a){
    int k=0;
    for(int i=0;i<4;++i){
        int j=k;while(j<(int)a.size()&&!a[j][i])++j;
        if(j==(int)a.size())continue;
        swap(a[k],a[j]);int m=invf[a[k][i]];
        for(int &x:a[k])x=M[x][m];
        for(int t=0;t<(int)a.size();++t)if(t!=k && a[t][i]){
            int z=a[t][i]; for(int l=0;l<4;++l)a[t][l]^=M[z][a[k][l]];
        }
        ++k;
    }
    a.resize(k);return a;
}
S dual(S a){
    int lead[4]={};S b;
    for(auto r:a){int i=0;while(!r[i])++i;lead[i]=1;}
    for(int i=0;i<4;++i)if(!lead[i]){
        V w{};w[i]=1;
        for(auto r:a){int j=0;while(!r[j])++j;w[j]=pw(r[i],4);}
        b.push_back(w);
    }
    return reduced(b);
}
void gen(int p,S& a,vector<S>& out){
    if(p==4){
        vector<pair<int,int>> free;
        for(int i=0;i<(int)a.size();++i){
            int j=0;while(!a[i][j])++j;
            for(int k=j+1;k<4;++k)if(none_of(a.begin(),a.end(),[k](V v){return v[k];}))free.emplace_back(i,k);
        }
        for(int t=0;t<(1<<(4*free.size()));++t){
            S b=a;int q=t;for(auto [i,j]:free){b[i][j]=q&15;q>>=4;}out.push_back(b);
        }
        return;
    }
    gen(p+1,a,out);V v{};v[p]=1;a.push_back(v);gen(p+1,a,out);a.pop_back();
}
uint64_t key(const S& a){
    uint64_t k=0;for(auto v:a)for(auto x:v)k=16*k+x;return k;
}
// The leading nonzero row has a nonzero entry; rows are whole 16-bit digits.
vector<array<int,7>> actions(const vector<S>& all,bool fixed){
    unordered_map<uint64_t,int> id;
    for(int i=0;i<(int)all.size();++i)assert(id.emplace(key(all[i]),i).second);
    vector<array<int,7>> out;
    for(auto &a:all){
        array<int,7> next{};
        for(int k=0;k<7;++k){
            S b=k==6?dual(a):a;
            for(V& r:b){
                if(k<3)swap(r[k],r[k+1]);
                if(k==3)r[0]=M[2][r[0]];
                if(k==4&&!fixed)r[0]=M[root3][r[0]];
                if(k==5)for(int& t:r)t=M[t][t];
            }
            next[k]=id.at(key(reduced(b)));
        }
        out.push_back(next);
    }
    return out;
}
int symbol(int x){return x^(__builtin_parity(x)?31:0);}
void emit(const S& d,const S& u,int i,int j,int count){
    vector<W> rows;
    auto block=[&](const S& a,int k){
        for(auto v:a)for(int t:{1,2,4,8}){
            W r=0;for(int m=0;m<12;++m){
                int z=M[t][M[v[m/3]][pw(root3,k*(m%3))]];
                r|=W(symbol(z))<<(5*m);
            }
            rows.push_back(r);
        }
    };
    block(d,0);block(u,1);block(dual(u),2);assert(rows.size()==24);
    cout<<i<<' '<<j<<' '<<count;
    for(W x:rows){
        assert(popcount(x)%4==0);
        for(W y:rows)assert(popcount(x&y)%2==0);
        cout<<' '<<x;
    }
    cout<<'\n';
}
int main(){
    for(int i=0;i<16;++i)for(int j=0;j<16;++j){
        int t=i;for(int k=j;k;k>>=1){
            if(k&1)M[i][j]^=t;t*=2;if(t>=16)t^=31;
        }
        if(M[i][j]==1)invf[i]=j;
    }
    for(int j=1;j<16;++j){assert(invf[j]);if(j>1&&pw(j,3)==1)root3=j;}
    assert(root3 && pw(2,5)==1);
    S a;vector<S> U,D;gen(0,a,U);for(auto &b:U)if(b.size()==2 && dual(b)==b)D.push_back(b);
    int n=U.size();assert(n==70161+2*4369+2 && D.size()==325);
    auto du=actions(U,false),dd=actions(D,true);
    vector<bool> seen(n*D.size());vector<int> queue;
    int cnt=0,tot=0;
    for(int p=0;p<(int)seen.size();++p)if(!seen[p]){
        queue={p};seen[p]=true;
        for(size_t pos=0;pos<queue.size();++pos){
            int i=queue[pos]/n,j=queue[pos]%n;
            for(int k=0;k<7;++k){
                int x=dd[i][k]*n+du[j][k];
                if(!seen[x]){seen[x]=1;queue.push_back(x);}
            }
        }
        emit(D[p/n],U[p%n],p/n,p%n,queue.size());++cnt;tot+=queue.size();
    }
    assert(tot==int(seen.size()));
    cerr<<"C15_PAIR_ORBITS "<<cnt<<" pairs "<<tot<<endl;
}
