// Binary Type II codes of length 72. Input: the right half of [I | P].
// Coordinate permutations only. No precomputed group, minimum-word list or hash.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using U = uint64_t;
using V = vector<int>;
using Rows = array<U,36>;
using Support = array<int,12>;
using Cells = vector<V>;
static string current;
static void require(bool ok, const string &why) {
    if (!ok) throw runtime_error(why);
}
static int wt(U x) { return static_cast<int>(bitset<64>(x).count()); }

struct Matrix {
    Rows p{}, q{}; // q is the transpose, hence the inverse
    string id;
    int score = 0;
    U order = 0;
    void read(istream &in) {
        require(bool(in >> id >> score >> order), "header");
        current=id;
        require(score>0 && score<=4096 && order>0, "range");
        for (int i=0;i<36;++i) {
            string row;
            require(bool(in >> row) && row.size()==36 && row.find_first_not_of("01")==string::npos, "row");
            for (int j=0;j<36;++j) if (row[j]=='1') {
                p[i]|=U(1)<<j;
                q[j]|=U(1)<<i;
            }
            require(wt(p[i])%4==3, "row weight");
            for (int j=0;j<i;++j) require(wt(p[i]&p[j])%2==0, "orthogonality");
        }
    }
    U column_sum(const V &cell) const {
        U sum=0;
        for (int j:cell) sum^=j<36 ? U(1)<<j : q[j-36];
        return sum;
    }
    bool maps_to(const Matrix &b,const V &perm) const {
        // The first 36 images determine the expected right half of each row.
        for (int i=0;i<36;++i) {
            U residue=0;
            for (int j=0;j<72;++j) if (j==i || (j>=36 && ((p[i]>>(j-36))&1))) {
                int to=perm[j];
                residue ^= to<36 ? b.p[to] : U(1)<<(to-36);
            }
            if (residue) return false;
        }
        return true;
    }
};

struct Design {
    Matrix m;
    vector<Support> edges;
    array<V,72> through;
    array<array<int,72>,72> co{};
    vector<array<int,4>> inter;
    vector<pair<U,U>> words;
    void visit(const Rows &rows,bool right,int start,int depth,U x,U y) {
        for (int i=start;i<36;++i) {
            const U a=x|(U(1)<<i), b=y^rows[i];
            const int w=depth+1+wt(b);
            if (w<12) throw runtime_error("short word");
            // At weight 12 the only overlap is a split of six and six.
            if (w==12 && (!right || depth+1<6)) words.emplace_back(right?b:a,right?a:b);
            if (depth+1<6) visit(rows,right,i+1,depth+1,a,b);
        }
    }
    explicit Design(const Matrix &input):m(input) {
        visit(m.p,false,0,0,0,0);
        visit(m.q,true,0,0,0,0);
        require(int(words.size())==m.score,"A12");
        sort(words.begin(),words.end());
        require(adjacent_find(words.begin(),words.end())==words.end(),"duplicate word");
        inter.resize(words.size());
        for (int i=0;i<m.score;++i) {
            auto [a,b]=words[i];
            Support s{};int n=0;
            for (int j=0;j<36;++j) if ((a>>j)&1) s[n++]=j;
            for (int j=0;j<36;++j) if ((b>>j)&1) s[n++]=j+36;
            require(n==12,"support");
            edges.push_back(s);
            for (int x:s) {
                through[x].push_back(i);
                for (int y:s) ++co[x][y];
            }
            for (int j=0;j<i;++j) {
                int k=wt(a&words[j].first)+wt(b&words[j].second);
                if (k>6 || k%2) throw runtime_error("intersection");
                ++inter[i][k/2]; ++inter[j][k/2];
            }
        }
        for (int i=0;i<72;++i) require(6*co[i][i]==m.score,"degree");
    }
    V key() const {
        V result{m.score};
        auto a=co;
        for (auto &row:a) sort(row.begin(),row.end());
        sort(a.begin(),a.end());
        for (auto &row:a) result.insert(result.end(),row.begin(),row.end());
        auto b=inter;sort(b.begin(),b.end());
        for (auto &row:b) result.insert(result.end(),row.begin(),row.end());
        return result;
    }
    template<class T> static int paint(const vector<T> &keys,V &labels) {
        V ord(keys.size());iota(ord.begin(),ord.end(),0);
        sort(ord.begin(),ord.end(),[&](int a,int b){return keys[a]<keys[b];});
        int k=-1,last=-1;
        for (int i:ord) {
            if (last==-1 || keys[last]!=keys[i]) ++k;
            labels[i]=k;last=i;
        }
        return k+1;
    }
    Cells refine(const V &pins) const {
        V x(72,0),y(m.score,0);
        for (int i=0;i<int(pins.size());++i) x[pins[i]]=i+1;
        int nx=int(pins.size())+1,ny=paint(inter,y);
        vector<array<int,13>> wk(m.score);
        vector<V> pk(72);
        for (;;) {
            for (int i=0;i<m.score;++i) {
                wk[i][0]=y[i];
                for (int k=0;k<12;++k) wk[i][k+1]=x[edges[i][k]];
                sort(wk[i].begin()+1,wk[i].end());
            }
            int b=paint(wk,y);
            for (int i=0;i<72;++i) {
                V &row=pk[i];row.clear();row.push_back(x[i]);
                for (int j=0;j<72;++j) row.push_back(x[j]*(m.score+1)+co[i][j]);
                sort(row.begin()+1,row.end());
                for (int w:through[i]) row.push_back(y[w]);
                sort(row.begin()+73,row.end());
            }
            int a=paint(pk,x);
            if (a==72 || (a==nx && b==ny)) {
                Cells parts(a);
                for (int i=0;i<72;++i) parts[x[i]].push_back(i);
                return parts;
            }
            nx=a;ny=b;
        }
    }
};

// Choose the smallest nonsingleton color class. An isomorphism respecting the
// ordered pins must preserve every color number, by induction on refinement.
static int choose(const Cells &a) {
    int k=-1;
    for (int i=0;i<int(a.size());++i)
        if (a[i].size()>1 && (k<0 || a[i].size()<a[k].size())) k=i;
    return k;
}
struct MapSearch {
    const Design &left,&right;
    vector<Cells> levels;
    V base,branch;
    MapSearch(const Design &a,const Design &b):left(a),right(b) {
        for (;;) {
            levels.push_back(left.refine(base));
            int k=choose(levels.back());
            if (k<0) break;
            branch.push_back(k);base.push_back(levels.back()[k][0]);
        }
    }
    bool consistent(const Cells &src,const Cells &dst) const {
        // A code map induces an invertible change of generator basis.
        // Thus every dependence between sums of source columns over cells
        // must hold for the corresponding target sums. Reduce both in step.
        Rows from{},to{};
        for (size_t i=0;i<src.size();++i) {
            U a=left.m.column_sum(src[i]), b=right.m.column_sum(dst[i]);
            for (int bit=35;bit>=0;--bit) if ((a>>bit)&1) {
                if (!from[bit]) {
                    from[bit]=a;to[bit]=b;
                    break;
                }
                a^=from[bit];b^=to[bit];
            }
            if (!a && b) return false;
        }
        return true;
    }
    bool exists(V &pins) const {
        size_t d=pins.size();const auto &src=levels[d];auto dst=right.refine(pins);
        if (src.size()!=dst.size()) return false;
        for (size_t i=0;i<src.size();++i) if (src[i].size()!=dst[i].size()) return false;
        if (d==base.size()) {
            V p(72);
            for (size_t i=0;i<72;++i) p[src[i][0]]=dst[i][0];
            for (size_t j=0;j<d;++j) if (p[base[j]]!=pins[j]) return false;
            return left.m.maps_to(right.m,p);
        }
        if (!consistent(src,dst)) return false;
        for (int z:dst[branch[d]]) {
            pins.push_back(z);bool found=exists(pins);pins.pop_back();
            if (found) return true;
        }
        return false;
    }
    U group_order() const {
        require(&left==&right,"group input");
        V prefix;U size=1;
        for (size_t d=0;d<base.size();++d) {
            U orbit=1; // the identity realizes the base point itself
            for (int z:levels[d][branch[d]]) if (z!=base[d]) {
                prefix.push_back(z);orbit+=exists(prefix);prefix.pop_back();
            }
            require(size<=UINT64_MAX/orbit,"order overflow");
            size*=orbit;prefix.push_back(base[d]);
        }
        return size;
    }
};

int main(int argc,char **argv) {
    try {
        require(argc>=2,"input files");
        map<V,vector<Matrix>> buckets;
        int checked=0,extra=0;
        for (int arg=1;arg<argc;++arg) {
            ifstream in(argv[arg]);require(bool(in),"input");
            while (in>>ws && !in.eof()) {
                Matrix m;m.read(in);Design a(m);
                U order=MapSearch(a,a).group_order();
                require(order==m.order,"group order: computed "+to_string(order));
                auto &ties=buckets[a.key()];
                for (auto &old:ties) {
                    ++extra;Design b(old);V pins;
                    require(!MapSearch(a,b).exists(pins),"equivalent to "+old.id);
                }
                ties.push_back(m);
                cout<<m.id<<' '<<a.words.size()<<' '<<order<<'\n';
                if (++checked%100==0) cerr<<"checked "<<checked<<'\n';
            }
            require(in.eof() && !in.bad(),"stream");
        }
        require(checked>0,"empty");
        cout<<"OK "<<checked<<' '<<buckets.size()<<' '<<extra<<'\n';
    } catch (const exception &e) {
        cerr<<"reject "<<current<<": "<<e.what()<<'\n';return 1;
    }
}
