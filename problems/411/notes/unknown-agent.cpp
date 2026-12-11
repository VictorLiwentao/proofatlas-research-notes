#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

// Enumerate unlabelled partitions (including empty bundles). The last agent's
// valuation is never sampled. The containment test quantifies over it.
template<int N> struct Search {
    using Part = std::array<int,N>;
    struct Live { int part, holes; };
    int m, masks;
    std::vector<Part> parts;
    std::vector<int> hole_table;
    std::mt19937 gen;
    explicit Search(int goods, unsigned seed): m(goods), masks(1<<goods),
        hole_table(1<<(N*(N-1))), gen(seed) {
        Part p{};
        enumerate(p,0,0);
        for(int code=0; code<(int)hole_table.size(); ++code) {
            // Hall's condition for assigning known agents after excluding b.
            int holes=(1<<N)-1;
            std::array<int,1<<(N-1)> neighbors{};
            for(int s=1; s<(1<<(N-1)); ++s) {
                int i=std::countr_zero((unsigned)s);
                neighbors[s]=neighbors[s&(s-1)]|((code>>(N*i))&((1<<N)-1));
                int a=std::popcount((unsigned)neighbors[s]), b=std::popcount((unsigned)s);
                if(a<b) {holes=0; break;}
                if(a==b) holes &= ~neighbors[s];
            }
            hole_table[code]=holes;
        }
    }
    void enumerate(Part& p,int g,int used) {
        if(g==m) {parts.push_back(p); return;}
        for(int j=0;j<std::min(N,used+1);++j) {
            p[j]|=1<<g;
            enumerate(p,g+1,std::max(used,j+1));
            p[j]^=1<<g;
        }
    }
    using Profile=std::array<std::vector<int>,N-1>;
    Profile profile(int trial) {
        Profile w;
        auto draw=[&](int bound){return int(gen()%bound);};
        std::vector<int> base(m);
        for(auto& v:base) v=draw(30)+1;
        std::vector<int> order(m);
        std::iota(order.begin(),order.end(),0);
        std::shuffle(order.begin(),order.end(),gen);
        for(int i=0;i<N-1;++i) {
            w[i].resize(m);
            auto perm=order;
            if(i) std::swap(perm[draw(m)],perm[draw(m)]);
            for(int g=0;g<m;++g) {
                int v=1;
                switch(trial%6) {
                  case 0: v=1000*base[g]+1+draw(31); break;
                  case 1: v=1+draw(1000); break;
                  case 2: v=100+20*(base[g]%3)+draw(31); break;
                  case 3: v=(1<<perm[g])+draw(7); break;
                  case 4: v=1+draw(13)+100*((g+i)%(N-1)==0)+80*(base[g]%5==0); break;
                  case 5: v=1+draw(7)+(base[g]%4==0?1000:base[g]); break;
                }
                w[i][g]=v;
            }
        }
        return w;
    }
    struct Result {int viable,single,fullholes,core,rounds,witness;};
    Result run(const Profile& w) const {
        std::array<std::vector<int>,N-1> val,trim;
        for(int i=0;i<N-1;++i) {
            val[i].resize(masks); trim[i].resize(masks);
            std::vector<int> least(masks,1<<28);
            for(int s=1;s<masks;++s) {
                int g=std::countr_zero((unsigned)s), t=s&(s-1);
                val[i][s]=val[i][t]+w[i][g];
                least[s]=std::min(least[t],w[i][g]);
                trim[i][s]=val[i][s]-least[s];
            }
        }
        std::vector<Live> live;
        int single=0,fullholes=0,witness=-1;
        for(int k=0;k<(int)parts.size();++k) {
            const Part& p=parts[k]; int code=0;
            for(int i=0;i<N-1;++i) {
                int threshold=0, acceptable=0;
                for(auto b:p) threshold=std::max(threshold,trim[i][b]);
                for(int j=0;j<N;++j) if(val[i][p[j]]>=threshold) acceptable|=1<<j;
                code|=acceptable<<(i*N);
            }
            int holes=hole_table[code];
            if(!holes) continue;
            live.push_back({k,holes});
            bool alone=true;
            for(int j=0;j<N;++j)
                if(!(holes&(1<<j)) && std::popcount((unsigned)p[j])>1) alone=false;
            single+=alone; fullholes+=(holes==(1<<N)-1);
            if(holes==(1<<N)-1) witness=k;
        }
        int viable=live.size(),rounds=0;
        while(!live.empty()) {
            std::vector<char> cover(masks,false);
            for(auto x:live) for(int j=0;j<N;++j)
                if(x.holes&(1<<j)) cover[parts[x.part][j]]=true;
            for(int g=0;g<m;++g) for(int s=0;s<masks;++s)
                if(!(s&(1<<g))) cover[s]|=cover[s|(1<<g)];
            std::vector<Live> keep;
            for(auto x:live) {
                bool ok=true;
                for(int j=0;j<N && ok;++j) {
                    if(x.holes&(1<<j)) continue;
                    int b=parts[x.part][j];
                    for(int bits=b;bits;bits&=bits-1)
                        if(!cover[b^(bits&-bits)]) {ok=false;break;}
                }
                if(ok) keep.push_back(x);
            }
            if(keep.size()==live.size()) break;
            ++rounds; live.swap(keep);
        }
        return {viable,single,fullholes,(int)live.size(),rounds,witness};
    }
    void emit(int t,const Profile& w,const Result& r) const {
            std::cout<<t<<','<<r.viable<<','<<r.single<<','<<r.fullholes<<','<<r.core<<','<<r.rounds<<',';
            for(int i=0;i<N-1;++i) for(int g=0;g<m;++g)
                std::cout<<(i==0 && g==0?"":" ")<<w[i][g];
            std::cout<<',';
            if(r.witness>=0) for(int j=0;j<N;++j) std::cout<<(j?" ":"")<<parts[r.witness][j];
            std::cout<<'\n';
    }
    Profile mutate(Profile w,const Result& r) {
        auto draw=[&](int bound){return int(gen()%bound);};
        int i=draw(N-1), g=draw(m);
        if(r.witness>=0 && draw(4)!=0) {
            // Make a formerly acceptable bundle lose a comparison in a
            // surviving partition. Prefer a one-unit crossing of the tie.
            const Part& p=parts[r.witness];
            std::vector<int> targets;
            for(int j=0;j<N;++j) if(std::popcount((unsigned)p[j])>=2) targets.push_back(j);
            if(!targets.empty()) {
                int d=targets[draw(targets.size())], b=(d+1+draw(N-1))%N;
                std::vector<int> goods;
                for(int h=0;h<m;++h) if(p[d]&(1<<h)) goods.push_back(h);
                int del=goods[draw(goods.size())];
                goods.erase(std::find(goods.begin(),goods.end(),del));
                g=goods[draw(goods.size())];
                int diff=0;
                for(int h=0;h<m;++h) {
                    if(p[b]&(1<<h)) diff+=w[i][h];
                    if((p[d]&(1<<h)) && h!=del) diff-=w[i][h];
                }
                w[i][g]=std::min(1000000,w[i][g]+std::max(1,diff+1));
                return w;
            }
        }
        if(draw(2)) std::swap(w[i][g],w[i][draw(m)]);
        else w[i][g]=std::min(1000000,1+draw(2*w[i][g]+40));
        return w;
    }
    void batch(int trials,bool attack) {
        std::cout<<"trial,viable,single,all_holes,core,rounds,weights,witness\n";
        Profile best{}; Result br{};
        for(int t=0;t<trials;++t) {
            bool restart=!attack || t%40==0;
            auto w=restart?profile(attack?t/40:t):mutate(best,br);
            auto r=run(w);
            emit(t,w,r);
            if(restart || std::pair(r.single,r.core)<=std::pair(br.single,br.core)) {
                best=w; br=r;
            }
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=5 && argc!=6) {std::cerr<<"usage: unknown-agent agents goods trials seed [attack]\n";return 2;}
    int n=std::stoi(argv[1]),m=std::stoi(argv[2]),trials=std::stoi(argv[3]);
    unsigned seed=std::stoul(argv[4]);
    if((n!=4 && n!=5)||m<n||m>13||trials<1) return 2;
    bool attack=argc==6 && std::string(argv[5])=="attack";
    if(argc==6 && !attack) return 2;
    if(n==4) Search<4>(m,seed).batch(trials,attack);
    else Search<5>(m,seed).batch(trials,attack);
}
