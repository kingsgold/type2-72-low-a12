// Exact integer tuples on one C5 split at a time. No WL, digest or group
// inference. Only the 60 moving positions are packed in a uint64_t.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using W=uint64_t;
using U=unsigned;
using H=uint16_t;
using Basis=array<W,24>;
using Key=vector<H>;
using Hit=array<int,16>;
struct Word {W x; U y;};
struct Class {Hit first{};long long count=0;};
struct Slices {
    W lift[4096]{};
    vector<array<vector<W>,13>> cell;
    Slices():cell(4096){
        for(U i=1;i<4096;++i)lift[i]=lift[i&(i-1)]|(W{31}<<(5*countr_zero(i)));
    }
    void add(W x,U t,U w,U rest,U twos,U fours){
        cell[t][w].push_back(x^lift[t]);
        while(rest){
            U j=rest&-rest;rest^=j;
            U next=w+((j&twos)?1:(j&fours)?3:5);
            if(next<=12)add(x,t^j,next,rest,twos,fours);
        }
    }
    void reset(const Basis& e){
        for(auto& row:cell)for(auto& v:row)v.clear();
        constexpr W ones=0x84210842108421ULL;
        W x=0;
        for(U i=0;i<(1u<<24);++i){
            if(i)x^=e[countr_zero(i)];
            W w=(x&ones)+((x>>1)&ones)+((x>>2)&ones)+((x>>3)&ones)+((x>>4)&ones);
            W b=(w>>1)&ones,d=(w>>2)&ones;
            U least=2*popcount(b)+popcount(d);
            if(least>12)continue;
            U twos=0,fours=0;
            for(int j=0;j<12;++j){twos|=((b>>(5*j))&1)<<j;fours|=((d>>(5*j))&1)<<j;}
            add(x,fours,least,4095,twos,fours);
        }
        assert(cell[0][0].size()==1 && !cell[0][0][0]);
    }
    vector<Word> words(const Hit& hit){
        vector<Word> ans;ans.reserve(hit[3]);U p=0;
        for(U i=0;i<4096;++i){
            if(i)p^=hit[4+countr_zero(i)];
            U t=p&4095,y=p>>12;int h=popcount(y);
            assert(y<4096);
            auto& row=cell[t];
            assert((h>4 || row[4-h].empty()) && (h>8 || row[8-h].empty()));
            for(W x:row[12-h])ans.push_back({x,y});
        }
        assert(int(ans.size())==hit[3]);return ans;
    }
};
static Key invariant(const vector<Word>& words){
    array<array<H,72>,72> co{};
    vector<array<H,4>> inter(words.size());
    for(size_t i=0;i<words.size();++i){
        auto [x,y]=words[i];int pts[12];int n=0;
        assert(popcount(x)+popcount(y)==12);
        for(W v=x;v;v&=v-1)pts[n++]=countr_zero(v);
        for(U v=y;v;v&=v-1)pts[n++]=60+countr_zero(v);
        for(int p:pts)for(int q:pts)++co[p][q];
        for(size_t j=0;j<i;++j){
            int k=popcount(x&words[j].x)+popcount(y&words[j].y);
            assert(k<=6 && !(k&1));++inter[i][k/2];++inter[j][k/2];
        }
    }
    for(int i=0;i<72;++i){assert(6*co[i][i]==words.size());sort(co[i].begin(),co[i].end());}
    sort(co.begin(),co.end());sort(inter.begin(),inter.end());
    Key key;key.reserve(72*72+4*words.size());
    for(auto &r:co)key.insert(key.end(),r.begin(),r.end());
    for(auto &r:inter)key.insert(key.end(),r.begin(),r.end());
    return key;
}
int main(){
    ifstream in("basis"),list("low.txt");ofstream hist("counts"),out("tuples");assert(in && list && hist && out);
    map<int,Basis> bases;map<Key,Class> classes;map<array<int,3>,int> totals;
    int i;while(in>>i){for(W& x:bases[i])in>>x;assert(in);}
    Slices buckets;Hit hit;int last=-1,rank=-1,idx=-1;long long n=0;
    while(list>>hit[0]){
        for(size_t k=1;k<hit.size();++k)list>>hit[k];assert(list);
        assert(hit[0]>last || (hit[0]==last && (hit[1]>rank || (hit[1]==rank && hit[2]>idx))));
        assert((hit[1]==11||hit[1]==12) && hit[3]>=0 && hit[3]<264 && hit[3]%6==0);
        if(last!=hit[0]){last=hit[0];buckets.reset(bases.at(last));}
        rank=hit[1];idx=hit[2];
        auto& rec=classes[invariant(buckets.words(hit))];
        if(!rec.count)rec.first=hit;
        ++rec.count;++totals[{last,rank,hit[3]}];
        if(++n%50000==0)cerr<<"CENSUS_PROGRESS "<<n<<' '<<classes.size()<<endl;
    }
    assert(list.eof() && n>0);
    for(auto &[s,m]:totals)hist<<s[0]<<' '<<s[1]<<' '<<s[2]<<' '<<m<<'\n';
    for(auto &[key,r]:classes){
        out<<r.count;for(int v:r.first)out<<' '<<v;out<<'\n';
        for(H x:key)out<<x<<' ';out<<'\n';
    }
    hist.flush();out.flush();assert(hist && out);
    cerr<<"CENSUS_EXACT "<<n<<' '<<classes.size()<<endl;return 0;
}
