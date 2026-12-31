// GPU rescan of the 12-cycle banks. Send every sub-264 lift, not a sample,
// to a separate CPU program. Compare the complete bins before using them.
#define main old_main
#include "glue.cu"
#undef main

template<int R> static void export_bank(const Seed &s,const Bank<12,R>& b,const H *cost,
                                        ofstream &out,ofstream &summary){
    vector<H> scores(b.rows.size());
    scan<12,R><<<(scores.size()+127)/128,128>>>(b.d,scores.size(),cost,b.result);
    CU(cudaGetLastError());
    CU(cudaMemcpy(scores.data(),b.result,scores.size()*sizeof(H),cudaMemcpyDeviceToHost));
    array<int,OUT+1> counts{};
    for(size_t j=0;j<scores.size();++j){
        int v=scores[j];assert(v==OUT || (v<=LIM && v%6==0));++counts[v];
        if(v>=264)continue;
        out<<s.id<<' '<<R<<' '<<j<<' '<<v;
        for(int i=0;i<R;++i){
            U x=(U(b.rows[j][i])<<12)|(1u<<i)|(R==11?2048:0);
            out<<' '<<x;
        }
        if(R==11)out<<' '<<(4095<<12);
        out<<'\n';
    }
    summary<<s.id<<' '<<R;
    for(int j=0;j<=OUT;++j)if(counts[j])summary<<' '<<j<<':'<<counts[j];
    summary<<'\n';
}
int main(){
    ifstream in("batch");ofstream out("low.txt"),summary("bins.txt");assert(in && out && summary);
    Bank<12,11> a;Bank<12,12> b;
    make12(a.rows,b.rows,1);a.upload();b.upload();
    Seed s{};s.c=12;s.basis.resize(24);s.f.resize(12);int n=0;
    while(in>>s.id>>s.a12){
        for(auto &x:s.basis)in>>x;for(auto &x:s.f)in>>x;assert(in);
        auto cost=cost_of(s);H *d=device<H>(cost.size());
        CU(cudaMemcpy(d,cost.data(),cost.size()*sizeof(H),cudaMemcpyHostToDevice));
        export_bank(s,a,d,out,summary);export_bank(s,b,d,out,summary);CU(cudaFree(d));
        ++n;
    }
    out.flush();summary.flush();assert(out && summary && in.eof() && n>0);
    cerr<<"CENSUS_BANKS "<<n<<endl;CU(cudaDeviceReset());return 0;
}
