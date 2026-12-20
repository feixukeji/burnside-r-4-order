// Exact certificate of a lower bound from an affine representation.
// Build with g++ -O3 -std=c++17 -march=native lower.cpp -o lower
// Run ./lower. No external files or group theory library are required.
// Stage 1 produces a candidate. Stage 2 checks it without using the search
// relations. Stage 3 replays concrete commutators and certifies ranks.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
constexpr int d = 6;
constexpr int last = 17;

void require(bool value, const string& diagnostic) {
    if (!value) throw runtime_error(diagnostic);
}

// Sparse vectors are sorted lists of positions of 1s. Matrices are lists
// of the images of the basis vectors. Dense rows use the low bit first.
using Indices = vector<int>;
using Map = vector<Indices>;
using Row = vector<uint64_t>;
using Word = string;  // one byte per letter, values 0 to 5

int blocks(int size) { return (size+63)/64; }
void flip(Row& x, int i) { x[i/64] ^= uint64_t(1) << (i%64); }
template<class Action> void visit(const Row& x, Action f) {
    for (int j = 0; j < int(x.size()); ++j)
        for (auto u = x[j]; u; u &= u-1) f(j*64 + __builtin_ctzll(u));
}
void xorInto(Row& x, const Row& a) {
    if (!a.empty()) {
        if (x.size() != a.size()) throw runtime_error("width mismatch");
        for (size_t j = 0; j < x.size(); ++j) x[j] ^= a[j];
    }
}
void add(Indices& x, const Indices& a) {
    Indices y;
    y.reserve(x.size()+a.size());
    set_symmetric_difference(x.begin(), x.end(), a.begin(), a.end(), back_inserter(y));
    x.swap(y);
}
Indices image(const Map& matrix, const Indices& x) {
    if (x.empty()) return {};
    if (x.size() == 1) return matrix[x.front()];
    Row bits(blocks(matrix.size()));
    for (int i : x) for (int j : matrix[i]) flip(bits, j);
    Indices y;
    visit(bits, [&](int i) { y.push_back(i); });
    return y;
}

struct Table {
    vector<Word> words;
    array<Map,d> R, L;
    int size() const { return int(words.size()); }
    void resizeMaps() {
        for (int c=0; c<d; ++c) { R[c].resize(size()); L[c].resize(size()); }
    }
};

namespace search {

// These 163 sample words were selected by retaining independent cubic
// relations in small truncations. The proof uses no completeness claim.
// For each support size s use the words written with digits 0,...,s-1.
// Copy the resulting table to each s-subset by increasing relabelling.
const char* samples = R"(
0 01 001 011 0001 012 021 0012 0021 0102
0112 0121 0122 0211 0212 0221 00012 00102 00112 00121
01012 01112 01121 01202 01212 02122 0123 0132 0213 0231
0312 0321 00123 00132 00213 00231 00312 01023 01123 01132
01203 01213 01223 01231 01232 01233 01302 01312 01321 01322
01323 02113 02123 02131 02132 02133 02313 001023 001123 011213
012232 013233 01234 01243 01324 01342 01423 01432 02134 02143
02314 02341 02413 02431 03124 03142 03214 03241 03412 04123
001234 001243 001342 002134 002341 003124 004123 011234 011324 011423
012034 012134 012234 012243 012314 012324 012334 012341 012342 012343
012344 012413 012423 013124 013234 013242 013243 013244 012345 012354
012435 012453 012534 013245 013254 013425 013452 013524 014235 014253
014352 014523 015234 021345 023145 023415 023451 023514 024135 031245
041235 051234 0013245 0024531 0124513 0125034 0134251 0134502 0135254 0140235
0143532 0151234 0214253 0215343 0231445 0234145 0234521 0242315 0243451 0250431
0251543 0314255 0314524 0321415 0324415 0340521 0343251 0345421 0345512 0352214
0423153 0431251 00441235
)";

// Gaussian elimination, including the operation of reducing many values
// into the quotient by the span of the equation rows.
struct Quotient {
    vector<Row> pivots;
    int dimension;
    explicit Quotient(int width): pivots(width), dimension(width) {}

    void impose(Row& x) {
        for (int i=0; i<int(x.size()); ++i) while (x[i]) {
            int j = 64*i + __builtin_ctzll(x[i]);
            auto& p = pivots[j];
            if (p.empty()) { p.swap(x); --dimension; return; }
            for (size_t k=i; k<x.size(); ++k) x[k] ^= p[k];
        }
    }
    void reduce(vector<Row>& values, Indices& labels) const {
        vector<Row> normal(pivots.size(), Row(blocks(dimension)));
        Indices keep;
        for (int i=int(pivots.size())-1; i>=0; --i) {
            if (pivots[i].empty()) {
                keep.push_back(labels[i]);
                flip(normal[i], dimension-int(keep.size()));
            } else {
                visit(pivots[i], [&](int j) {
                    if (j>i) xorInto(normal[i], normal[j]);
                });
            }
        }
        reverse(keep.begin(), keep.end());
        labels.swap(keep);
        for (auto& x : values) if (!x.empty()) {
            Row y(blocks(dimension));
            visit(x, [&](int j) { xorInto(y, normal[j]); });
            x.swap(y);
        }
    }
};

// At cutoff t, add coordinates of degree t, on support {0,...,s-1}.
// A border is a nonbasis word of the form w X_j or X_i w with w in the
// old basis. Each border has a known reduction below t and an unknown
// contribution 'tail' in the new degree. Tail variables suffice at
// borders whose prefix and suffix of length one less are both basis words.
struct Extension {
    struct Border { Word word; int right=-1, left=-1; };
    const Table& a;
    const Indices& support;
    const unordered_map<Word,int>& id;
    const int t, s, n, mask;
    vector<Border> borders;
    Indices right, left, variables;
    vector<Row> tail;

    Extension(const Table& a, const Indices& support,
              const unordered_map<Word,int>& id, int t, int s):
        a(a), support(support), id(id), t(t), s(s), n(a.size()),
        mask((1<<s)-1), right(s*n,-1), left(s*n,-1) {
        unordered_map<Word,int> pos;
        auto registerWord = [&](const Word& w, int r, int l) {
            if (id.count(w)) return;
            auto entry = pos.emplace(w, borders.size());
            if (entry.second) borders.push_back({w});
            Border& b = borders[entry.first->second];
            if (r>=0) b.right = r;
            if (l>=0) b.left = l;
        };
        for (int i=0; i<n; ++i) if ((support[i]&~mask)==0) {
            for (int c=0; c<s; ++c) if ((support[i]|(1<<c))==mask) {
                registerWord(a.words[i]+char(c), c*n+i, -1);
                registerWord(char(c)+a.words[i], -1, c*n+i);
            }
        }
        sort(borders.begin(), borders.end(), [](const Border& x, const Border& y) {
            if (x.word.size()!=y.word.size()) return x.word.size()<y.word.size();
            return x.word<y.word;
        });
        for (int k=0; k<int(borders.size()); ++k) {
            auto& b = borders[k];
            if (b.right>=0) right[b.right]=k;
            if (b.left>=0) left[b.left]=k;
            if (b.right>=0 && b.left>=0) variables.push_back(k);
        }
    }
    void accumulate(Row& row, int k) const {
        if (k>=0) xorInto(row,tail[k]);
    }

    // For a nonminimal border X_i w X_j reduce its nonbasis suffix or
    // prefix by the previous table. Multiplication by the remaining letter
    // kills any correction of degree t. All resulting borders come later.
    void initialize() {
        int count = variables.size(), width = blocks(count);
        tail.resize(borders.size());
        for (int k=int(borders.size())-1; k>=0; --k) {
            const Border& b = borders[k];
            const Word& w = b.word;
            Row& h = tail[k];
            h.resize(width);
            if (b.right>=0 && b.left>=0) { flip(h,--count); continue; }
            int x=w.front(), y=w.back();
            int i=id.at(w.substr(1,w.size()-2));
            auto use = [&](int j) {
                if (j!=-1 && j<=k) throw runtime_error("tail order");
                accumulate(h,j);
            };
            if (b.left<0) {
                for (int z : a.R[y][i]) use(left[x*n+z]);
            } else {
                for (int z : a.L[x][i]) use(right[y*n+z]);
            }
            if (all_of(h.begin(),h.end(),[](uint64_t u){return u==0;})) h.clear();
        }
        require(count==0, "tail variable count");
    }
    // Resolve overlaps X_x w X_y by equating their two expansions.
    void overlaps() {
        int m=variables.size();
        Quotient quotient(m);
        Row row;
        for (int i=n-1; i>=0; --i) {
            if (int(a.words[i].size())+2>t || (support[i]&~mask)) continue;
            for (int x=0; x<s; ++x) for (int y=0; y<s; ++y) {
                if ((support[i]|(1<<x)|(1<<y))!=mask) continue;
                const auto& l=a.L[x][i];
                const auto& r=a.R[y][i];
                if (l.size()==1 && a.words[l[0]]==char(x)+a.words[i]) continue;
                if (r.size()==1 && a.words[r[0]]==a.words[i]+char(y)) continue;
                row.assign(blocks(m),0);
                for (int z:l) accumulate(row,right[y*n+z]);
                for (int z:r) accumulate(row,left[x*n+z]);
                quotient.impose(row);
            }
        }
        quotient.reduce(tail,variables);
    }
    // For g given by a sample, use (g-1)^3=(1+g^2)(1+g).
    // A coordinate created in degree t cannot be multiplied by another
    // X. The degree-t increments thus come from the last letter selected.
    void cubic(const vector<Word>& words) {
        int m=variables.size();
        Quotient quotient(m);
        for (const Word& w:words) if (int(w.size())<=t) {
            Row row(blocks(m));
            Indices v{0};
            for (int c:w+w) add(v,image(a.R[c],v));
            add(v,{0});
            for (int c:w) {
                for (int i:v) if ((support[i]|(1<<c))==mask)
                    accumulate(row,right[c*n+i]);
                add(v,image(a.R[c],v));
            }
            quotient.impose(row);
        }
        quotient.reduce(tail,variables);
        for (int k:variables)
            require(int(borders[k].word.size())==t,"sample selection");
    }
    void append(Table& b, Indices& nextSupport, int target) const {
        Indices sub, ren(n,-1);
        for (int i=0; i<d; ++i) if ((target>>i)&1) sub.push_back(i);
        auto rename = [&](Word w) {
            for (char& c:w) c=char(sub.at(int(c)));
            return w;
        };
        for (int i=0; i<n; ++i) if ((support[i]&~mask)==0)
            ren[i]=id.at(rename(a.words[i]));
        int offset=b.size();
        for (int k:variables) {
            b.words.push_back(rename(borders[k].word));
            nextSupport.push_back(target);
        }
        auto emit = [&](array<Map,d>& map, int key, int k) {
            if (key<0) return;
            Indices& v=map[sub[key/n]].at(ren[key%n]);
            visit(tail[k],[&](int h){ v.push_back(offset+h); });
        };
        for (int k=0; k<int(borders.size()); ++k) {
            emit(b.R,borders[k].right,k);
            emit(b.L,borders[k].left,k);
        }
    }
};

Table candidate() {
    array<vector<Word>,d+1> sets;
    istringstream input(samples);
    for (Word w; input>>w; ) {
        for (char& c:w) { c-='0'; require(0<=c && c<d,"sample digit"); }
        sets[1+*max_element(w.begin(),w.end())].push_back(w);
    }
    Table a;
    a.words.emplace_back();
    a.resizeMaps();
    Indices support{0};
    for (int t=1; t<=last; ++t) {
        Table b=a;
        Indices nextSupport=support;
        unordered_map<Word,int> id;
        for (int j=0; j<a.size(); ++j) id[a.words[j]]=j;
        for (int s=1; s<=min(d,t); ++s) {
            Extension extension(a,support,id,t,s);
            extension.initialize();
            extension.overlaps();
            extension.cubic(sets[s]);
            for (int mask=1; mask<(1<<d); ++mask)
                if (__builtin_popcount(unsigned(mask))==s)
                    extension.append(b,nextSupport,mask);
        }
        b.resizeMaps();
        a=move(b);
        support=move(nextSupport);
        cout<<"candidate degree "<<t<<" dimension "<<a.size()<<endl;
    }
    return a;
}
} // namespace search

namespace check {

// The checker below uses only the proposed basis and multiplication
// tables. It does not inspect the samples or any search-stage identity.
struct Algebra {
    const Table& a;
    const int n;
    Indices prefix;
    array<int,last+2> first{};

    explicit Algebra(const Table& table): a(table), n(a.size()), prefix(n) {
        require(n>0 && a.words[0].empty(), "unit");
        for (int c=0; c<d; ++c)
            require(int(a.R[c].size())==n && int(a.L[c].size())==n &&
                    a.R[c][0]==a.L[c][0], "letter maps");
        unordered_map<Word,int> index;
        int degree=-1;
        for (int i=0; i<n; ++i) {
            const auto& w=a.words[i];
            int k=w.size();
            require(k<=last && degree<=k, "degree order");
            while (degree<k) first[++degree]=i;
            if (i>0) {
                require(!w.empty() && 0<=w.back() && w.back()<d, "basis word");
                prefix[i]=index.at(w.substr(0,k-1));
                require(a.R[int(w.back())][prefix[i]]==Indices{i}, "basis evaluation");
            }
            require(index.emplace(w,i).second, "duplicate basis word");
            for (int c=0; c<d; ++c) for (const auto* column:{&a.R[c][i],&a.L[c][i]}) {
                int prev=-1;
                for (int j:*column) {
                    if (j<=prev || j>=n || int(a.words[j].size())<=k)
                        throw runtime_error("sparse encoding or filtration");
                    prev=j;
                }
            }
        }
        while (degree<=last) first[++degree]=n;
        for (int c=0; c<d; ++c) require(index.count(Word(1,char(c))),"missing letter");
        cout<<"basis and filtration checked"<<endl;
    }
    Indices r(const Indices& x,int c=0) const { return image(a.R[c],x); }
    Indices l(const Indices& x,int c=0) const { return image(a.L[c],x); }

    void associative() const {
        for (int i=0; i<d; ++i) for (int j=0; j<d; ++j)
            for (int k=0; k<n; ++k)
                if (r(a.L[i][k],j)!=l(a.R[j][k],i))
                    throw runtime_error("noncommuting left and right maps");
        cout<<"left and right maps commute"<<endl;
    }
    void sandwich() const {
        require(r(r(a.R[0][0])).empty(),"generator cube");
        for (int k=0; k<n; ++k) {
            auto x=r(a.L[0][k]);
            if (l(x)!=r(x)) throw runtime_error("sandwich identity");
        }
        cout<<"cube and sandwich identity checked"<<endl;
    }

    // Generator substitutions, in the variables x_i = 1 + X_i.
    // Star reverses order, so its new letters act on the left.
    enum Mode { cycle, swapFirst, invertFirst, multiplyFirst, star };
    Indices update(const Indices& x,int c,Mode op) const {
        if (op==star) {
            auto y=l(x,c); add(y,l(y,c)); return y;
        }
        if (op==cycle) return r(x,(c+1)%d);
        if (op==swapFirst) return r(x,c<2?1-c:c);
        auto y=r(x,c);
        if (c==0 && op==invertFirst) add(y,r(y));
        if (c==0 && op==multiplyFirst) {
            add(y,r(y,1));
            add(y,r(x,1));
        }
        return y;
    }
    void substitution(Mode op) const {
        Map P(n); P[0]={0};
        for (int k=1; k<n; ++k)
            P[k]=update(P[prefix[k]],a.words[k].back(),op);
        for (int c=0; c<d; ++c) for (int k=0; k<n; ++k)
            if (image(P,a.R[c][k])!=update(P[k],c,op))
                throw runtime_error("substitution");
        if (op==star) for (int k=0; k<n; ++k) {
            auto p=P[k]; add(p,{k});
            auto xp=l(p);
            auto u=l(xp); add(u,r(xp)); add(u,r(r(p)));
            if (!u.empty()) throw runtime_error("trace identity");
        }
        const char* name[]={"cycle","swap","inversion","transvection","star and trace"};
        cout<<name[op]<<" checked"<<endl;
    }
    void verify() const {
        associative();
        sandwich();
        for (Mode op:{cycle,swapFirst,invertFirst,multiplyFirst,star})
            substitution(op);
    }
};

// Only elementary binary row operations are used. This echelon basis
// chooses the highest occupied bit, independently of the search phase.
struct Span {
    int rank=0;
    vector<Row> basis;
    explicit Span(int n):basis(n) {}
    void insert(Row x) {
        for (int j=int(x.size())-1; j>=0; --j) while (x[j]) {
            int lead=j*64+63-__builtin_clzll(x[j]);
            Row& pivot=basis.at(lead);
            if (pivot.empty()) {
                pivot.swap(x);
                ++rank;
                return;
            }
            for (int h=0; h<=j; ++h) x[h]^=pivot[h];
        }
    }
};

} // namespace check

namespace affine {

using Module = array<Indices,d>;

// Truncated linear actions. Indices >= cap are discarded.
Indices act(const Map& map, const Indices& v, int cap) {
    if (v.empty()) return {};
    Row x(blocks(cap));
    for (int i:v) for (int j:map[i]) {
        if (j>=cap) break;
        flip(x,j);
    }
    Indices y;
    visit(x,[&](int i){y.push_back(i);});
    return y;
}
Row pack(const Module& m,int lo,int hi) {
    Row out(blocks(d*(hi-lo)));
    for (int c=0; c<d; ++c) for (int i:m[c]) {
        if (i<lo || i>=hi) throw runtime_error("translation degree");
        flip(out,c*(hi-lo)+i-lo);
    }
    return out;
}

// Evaluate a short left-normed commutator by writing out its signed
// group word. In this temporary list signs are attached to digits 1..6.
struct Pair {
    Module m;
    Indices H;
};
Pair initial(const Table& a, const Word& w, int cap, int acap) {
    Indices signedWord;
    for (int c:w) {
        Indices u;
        if (!signedWord.empty()) {
            for (auto j=signedWord.rbegin(); j!=signedWord.rend(); ++j)
                u.push_back(-*j);
            u.push_back(-c-1);
            u.insert(u.end(),signedWord.begin(),signedWord.end());
        }
        u.push_back(c+1);
        signedWord.swap(u);
    }
    Pair out;
    out.H={0}; // actor, including the constant, until the last line
    for (int j:signedWord) {
        int c=abs(j)-1;
        auto multiply = [&](Indices& v,int limit) {
            auto y=act(a.R[c],v,limit);
            if (j<0) add(y,act(a.R[c],y,limit));
            add(v,y);
        };
        if (j<0) add(out.m[c],{0});
        for (auto& v:out.m) multiply(v,cap);
        if (j>0) add(out.m[c],{0});
        multiply(out.H,acap);
    }
    add(out.H,{0});
    return out;
}

// Choose candidate commutator words, retaining their original labels.
// This stage need not span every possible image. The independent replay
// below starts again with just those labels and the checked algebra.
struct Candidate {
    Word label;
    Module m;
};
vector<vector<Word>> choose(const check::Algebra& alg) {
    const auto& a=alg.a;
    const auto& first=alg.first;
    vector<vector<Word>> words(17);
    vector<Candidate> parents;
    for (int k=2; k<=16; ++k) {
        int extra = k==2 ? 0 : k<=5 ? 2 : k<=9 ? 1 : 0;
        int lo=first[k-1], cap=first[k+extra];
        search::Quotient selection(d*(cap-lo));
        vector<Candidate> children;
        auto offer = [&](const Word& w,Module m) {
            Row row=pack(m,lo,cap);
            int old=selection.dimension;
            selection.impose(row);
            if (selection.dimension<old) {
                children.push_back({w,move(m)});
                words[k].push_back(w);
            }
        };
        if (k<=3) {
            int count=k==2?d*d:d*d*d;
            for (int z=0; z<count; ++z) {
                Word w(k,0); int b=z;
                for (char& c:w) { c=char(b%d); b/=d; }
                offer(w,initial(a,w,cap,first[k+extra+1]).m);
            }
        } else for (const auto& parent:parents) {
            // Project H=sum X_i m_i. Bracketing with letter c gives
            // m X_c + e_c x_c^(-1) H x_c at the retained precision.
            Indices H;
            for (int j=0; j<d; ++j)
                add(H,act(a.L[j],parent.m[j],cap));
            for (int c=0; c<d; ++c) {
                Module m;
                for (int j=0; j<d; ++j) m[j]=act(a.R[c],parent.m[j],cap);
                Indices v=H;
                add(v,act(a.R[c],v,cap));
                Indices x=act(a.L[c],v,cap);
                add(v,x); add(v,act(a.L[c],x,cap));
                add(m[c],v);
                offer(parent.label+char(c),move(m));
            }
        }
        parents.swap(children);
    }
    return words;
}

// Direct replay on the checked tables, propagating the actor separately
// from the translation. Each word is a left-normed commutator of the
// specified free generators. 'stop' means to take the translation mod J^stop.
Module evaluate(const check::Algebra& alg, const Word& w, int stop) {
    const Table& a=alg.a;
    const auto& first=alg.first;
    int extra=stop-int(w.size());
    require(0<=extra && extra<=2 && int(w.size())>extra,"word precision");
    for (int c:w) require(0<=c && c<d,"witness digit");
    int start=extra+1;
    Pair p=initial(a,w.substr(0,start),first[start+extra],first[start+extra+1]);
    for (int k=start; k<int(w.size()); ++k) {
        int c=w[k], cap=first[k+extra+1], acap=first[k+extra+2];
        // H' = x_c^(-1)(H X_c + X_c H), up to the first omitted degree.
        Indices q=act(a.R[c],p.H,acap);
        add(q,act(a.L[c],p.H,acap));
        auto x=act(a.L[c],q,acap);
        add(q,x); add(q,act(a.L[c],x,acap));
        // m' = m X_c + e_c(H + H'), at the same relative precision.
        for (auto& v:p.m) v=act(a.R[c],v,cap);
        add(p.m[c],p.H);
        add(p.m[c],Indices(q.begin(),lower_bound(q.begin(),q.end(),cap)));
        p.H.swap(q);
    }
    return p.m;
}

void verify(const check::Algebra& alg, const vector<vector<Word>>& words) {
    // For [a,b] use gamma_a / gamma_(b+1) and translations modulo J^b.
    int total=12; // |B/B'|=4^6
    int high=0;
    for (int a=2; a<=16; ) {
        int b=(a==5?7:a==9?10:a);
        require(b<=2*a-1, "translation additivity");
        int lo=alg.first[a-1], hi=alg.first[b];
        check::Span span(d*(hi-lo));
        for (int k=a; k<=b; ++k) for (const Word& w:words.at(k)) {
            require(int(w.size())==k,"witness length");
            span.insert(pack(evaluate(alg,w,b),lo,hi));
        }
        cout<<"weights "<<a<<" to "<<b<<" rank "<<span.rank<<endl;
        total+=span.rank;
        if (a>=11) high+=span.rank;
        a=b+1;
    }
    cout<<"sum from weight 11 through 16 "<<high<<'\n'
        <<"lower bound for log2 of |B(6,4)| "<<total<<endl;
}
} // namespace affine

int main() {
    try {
        Table a=search::candidate();
        check::Algebra algebra(a);
        algebra.verify();
        auto labels=affine::choose(algebra);
        affine::verify(algebra,labels);
    } catch (const exception& e) {
        cerr<<"certificate failed: "<<e.what()<<endl;
        return 1;
    }
}
