// WL-only fast preselector. Reuse the original DFS/labeler; no group search here.
#define main extract_main
#include "extract.cpp"
#undef main
#include <stdexcept>
int main(){
    std::ios::sync_with_stdio(false);
    std::string line;
    int id;
    while(std::cin>>id){
        std::vector<u128> rows(36);
        for(auto &row:rows){
            if(!(std::cin>>line)||line.size()!=72)return 1;
            for(int j=0;j<72;++j)row|=u128(line[j]=='1')<<j;
        }
        std::vector<int> all(72),p,q,other;std::iota(all.begin(),all.end(),0);
        std::vector<uint64_t> trans;
        ExtractCtx ctx{};ctx.n=72;ctx.k=36;ctx.max_w=12;ctx.half_w=6;ctx.counts.assign(13,0);
        if(rref_with_transform(rows,all,ctx.g1,trans,p)!=36)return 2;
        for(int j:all)if(std::find(p.begin(),p.end(),j)==p.end())other.push_back(j);
        trans.clear();if(rref_with_transform(rows,other,ctx.g2,trans,q)!=36)return 3;
        ctx.dfs1(0,0,0);ctx.dfs2(0,0,0);
        if(ctx.counts[4]||ctx.counts[8])return 4;
        auto hg=build_hypergraph_and_wl(ctx.w12_words,72,12);
        std::cout<<id<<' '<<ctx.counts[12]<<' '<<hg.wl_hash<<'\n';
    }
    return 0;
}
