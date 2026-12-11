// Verify the 8-vertex graph atlas covers every labeled graph exactly once up to isomorphism.
// For each type output its multiplicity and sampled implications G => G union pi(G).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Table = std::array<std::array<Mask,256>,4>;

Table lookup(const std::array<int,8>& p) {
    std::array<Mask,32> bit{};
    for (int j=0; j<8; ++j) for (int i=0; i<j; ++i) {
        const int a = std::min(p[i],p[j]), b = std::max(p[i],p[j]);
        bit[j*(j-1)/2+i] = Mask{1} << (b*(b-1)/2+a);
    }
    Table tab{};
    for (int b=0; b<4; ++b) for (int s=1; s<256; ++s)
        tab[b][s] = tab[b][s & (s-1)] | bit[8*b+__builtin_ctz(s)];
    return tab;
}

Mask image(const Mask x, const Table& tab) {
    return tab[0][x&255] | tab[1][(x>>8)&255] | tab[2][(x>>16)&255] | tab[3][x>>24];
}

int main(int argc,char** argv) {
    if (argc != 3) throw std::invalid_argument("provide graph8.g6 and a positive permutation stride");
    const int stride=std::stoi(argv[2]);
    if (stride<1) throw std::invalid_argument("stride must be positive");
    std::ifstream input(argv[1]);
    std::vector<Mask> reps;
    std::string code;
    while (input>>code) {
        if (code.size()!=6 || code.front()!='G') throw std::runtime_error("invalid graph6 record");
        Mask x=0;
        for (int i=0; i<28; ++i)
            if ((code[1+i/6]-63) & (1<<(5-i%6))) x |= Mask{1}<<i;
        reps.push_back(x);
    }
    if (reps.size()!=12346) throw std::runtime_error("incomplete atlas");
    const int types=reps.size();
    constexpr std::uint16_t missing=65535;
    std::vector<std::uint16_t> owner(Mask{1}<<28, missing);
    std::vector<int> sizes(types);
    std::array<int,8> permutation;
    std::iota(permutation.begin(),permutation.end(),0);
    std::vector<Table> witness_permutations;
    int index=0;
    do {
        auto tab=lookup(permutation);
        if (index%stride==0) witness_permutations.push_back(tab);
        ++index;
        for (int t=0; t<types; ++t) {
            auto& type=owner[image(reps[t],tab)];
            if (type==missing) { type=t; ++sizes[t]; }
            else if (type!=t) throw std::runtime_error("two atlas entries are isomorphic");
        }
    } while (std::next_permutation(permutation.begin(),permutation.end()));
    if (std::accumulate(sizes.begin(),sizes.end(),0)!=(1<<28))
        throw std::runtime_error("labeled graphs missing from atlas");
    std::vector<int> stamp(types,-1);
    for (int t=0; t<types; ++t) {
        std::cout << reps[t] << ' ' << sizes[t];
        for (const auto& tab : witness_permutations) {
            auto target=owner[reps[t] | image(reps[t],tab)];
            if (target!=t && stamp[target]!=t) {
                stamp[target]=t;
                std::cout << ' ' << target;
            }
        }
        std::cout << '\n';
    }
}
