// Exact three-color tensor ranks for the four full-support weight-13 blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using Row=std::vector<uint64_t>;
constexpr int zero=3;

int bracket(int x,int y) {
    return x==zero || y==zero || x==y ? zero : 3^x^y;
}

class Echelon {
    std::vector<Row> pivots;
public:
    int rank=0;

    explicit Echelon(int width):pivots(width) {}

    void insert(Row row) {
        for (int j=int(row.size())-1; j>=0; --j) while (row[j]) {
            int k=64*j+63-__builtin_clzll(row[j]);
            auto& basis=pivots[k];
            if (basis.empty()) {
                basis=std::move(row);
                ++rank;
                return;
            }
            for (int h=0; h<=j; ++h) row[h]^=basis[h];
        }
    }
};

void flip(Row& row,int bit) {
    row[bit/64]^=uint64_t(1)<<(bit%64);
}

std::vector<Row> tests(int m,int count) {
    const int r=m+m%2;
    std::array<int,8> colors{};
    std::vector<Row> out;
    for (int x=0; x<r; ++x) for (int y=x+1; y<r; ++y) {
        colors[x]=0;
        colors[y]=1;
        std::vector<std::pair<int,int>> pairs;
        auto match=[&](auto&& self,unsigned left) -> void {
            if (!left) {
                Row row((count*3+63)/64);
                auto assign=[&](auto&& next,size_t k) -> void {
                    if (k==pairs.size()) {
                        int index=0;
                        for (int j=m-1; j>=0; --j) index=3*index+colors[j];
                        for (int c=0; c<3; ++c)
                            if ((r==m?c:bracket(c,colors[m]))==2) flip(row,3*index+c);
                        return;
                    }
                    auto [a,b]=pairs[k];
                    for (int c=0; c<3; ++c) {
                        colors[a]=colors[b]=c;
                        next(next,k+1);
                    }
                };
                assign(assign,0);
                out.push_back(std::move(row));
                return;
            }
            int a=__builtin_ctz(left);
            left^=1u<<a;
            for (unsigned bits=left; bits; bits&=bits-1) {
                int b=__builtin_ctz(bits);
                pairs.push_back({a,b});
                self(self,left^(1u<<b));
                pairs.pop_back();
            }
        };
        match(match,((1u<<r)-1)^((1u<<x)|(1u<<y)));
    }
    return out;
}

int rank(int m,bool special) {
    std::vector<int> actors(m-1+2*special);
    std::iota(actors.begin(),actors.end(),1);
    int count=1;
    for (int i=0; i<m; ++i) count*=3;
    std::vector<std::array<int,9>> assignments(count);
    for (int i=0; i<count; ++i) {
        int j=i;
        for (int k=0; k<m; ++k) {
            assignments[i][k]=j%3;
            j/=3;
        }
    }
    auto read=tests(m,count);
    Echelon rows(read.size());
    do {
        Row row((count*3+63)/64);
        for (int i=0; i<count; ++i) {
            unsigned value=0;
            for (int color=0; color<(special?3:1); ++color) {
                int state=assignments[i][0];
                for (int actor:actors) {
                    state=bracket(state,actor<m?assignments[i][actor]:color);
                    if (state==zero) break;
                }
                if (state!=zero) value^=1u<<state;
            }
            for (int k=0; k<3; ++k) if ((value>>k)&1) {
                flip(row,3*i+k);
            }
        }
        Row values((read.size()+63)/64);
        for (size_t i=0; i<read.size(); ++i) {
            uint64_t dot=0;
            for (size_t j=0; j<row.size(); ++j) dot^=row[j]&read[i][j];
            if (__builtin_parityll(dot)) flip(values,i);
        }
        rows.insert(std::move(values));
    } while (std::next_permutation(actors.begin(),actors.end()));
    return rows.rank;
}

int main() {
    for (int x=0; x<3; ++x) for (int y=0; y<3; ++y) {
        unsigned sum=0;
        for (int z=0; z<3; ++z) {
            int value=bracket(bracket(bracket(x,z),y),z);
            if (value!=zero) sum^=1u<<value;
        }
        int output=bracket(x,y);
        if (sum!=(output==zero?0u:1u<<output))
            throw std::runtime_error("triple insertion");
    }
    for (auto [m,special,expected]:{
            std::array{7,0,84},std::array{6,1,35},std::array{5,0,14},std::array{4,1,6}}) {
        int actual=rank(m,special);
        std::cout<<"ordinary names "<<m<<" special pair "<<special<<" rank "<<actual<<'\n';
        if (actual!=expected) throw std::runtime_error("color rank");
    }
}
