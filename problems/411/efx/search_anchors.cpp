// g++ -std=c++17 -O3 search_anchors.cpp -o search_anchors
// Arguments: agents goods trials seed [fixed]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
constexpr int MaxAgents = 5, MaxGoods = 12;
using Matching = std::array<int, MaxAgents>;

struct Instance {
    int n, m;
    bool fixed;
    int value[MaxAgents][MaxGoods]{};
    std::vector<int> total[MaxAgents], trim[MaxAgents];
    std::uint64_t best = 0;
    std::vector<Matching> optimal;
    Matching singletons{}, owner_to_bundle{};
    std::array<Mask, MaxAgents> bundles{};

    void prepare_tables() {
        for (int i = 0; i < n; ++i) {
            total[i].assign(1u << m, 0);
            trim[i].assign(1u << m, 0);
            for (Mask b = 1; b < (1u << m); ++b) {
                Mask rest = b & (b - 1);
                int g = __builtin_ctz(b);
                total[i][b] = total[i][rest] + value[i][g];
                if (rest) {
                    trim[i][b] = std::max(total[i][rest], trim[i][rest] + value[i][g]);
                }
            }
        }
    }

    void max_product(int i, Mask used, std::uint64_t product) {
        if (i == n) {
            if (product > best) {
                best = product;
                optimal.clear();
            }
            if (product == best) optimal.push_back(singletons);
            return;
        }
        for (int g = 0; g < m; ++g) {
            if (used & (1u << g)) continue;
            singletons[i] = g;
            max_product(i + 1, used | (1u << g), product * value[i][g]);
        }
    }

    bool match(int i, Mask free_bundles, const std::array<Mask, MaxAgents>& choices) {
        if (i == n) return true;
        for (Mask candidates = choices.at(i) & free_bundles; candidates; candidates &= candidates - 1) {
            Mask choice = candidates & -candidates;
            owner_to_bundle.at(i) = __builtin_ctz(choice);
            if (match(i + 1, free_bundles ^ choice, choices)) return true;
        }
        return false;
    }

    void independently_verify() const {
        for (int i = 0; i < n; ++i) {
            int own = 0;
            for (int g = 0; g < m; ++g)
                if (bundles[owner_to_bundle[i]] & (1u << g)) own += value[i][g];
            for (int j = 0; j < n; ++j) {
                Mask other = bundles[j];
                for (int h = 0; h < m; ++h) {
                    if (!(other & (1u << h))) continue;
                    int trimmed = 0;
                    for (int g = 0; g < m; ++g)
                        if (h != g && (other & (1u << g))) trimmed += value[i][g];
                    if (own < trimmed) throw std::logic_error("Invalid EFX witness");
                }
            }
        }
    }

    bool try_partition(Mask remaining) {
        if (remaining) {
            Mask good = remaining & -remaining;
            for (int j = 0; j < n; ++j) {
                bundles[j] |= good;
                if (try_partition(remaining ^ good)) return true;
                bundles[j] ^= good;
            }
            return false;
        }
        std::array<Mask, MaxAgents> choices{};
        for (int i = 0; i < n; ++i) {
            int threshold = 0;
            for (int j = 0; j < n; ++j) threshold = std::max(threshold, trim[i][bundles[j]]);
            for (int j = 0; j < n; ++j) {
                if ((!fixed || i == j) && total[i][bundles[j]] >= threshold) choices[i] |= 1u << j;
            }
            if (!choices[i]) return false;
        }
        if (!match(0, (1u << n) - 1, choices)) return false;
        independently_verify();
        return true;
    }

    bool has_extension() {
        prepare_tables();
        best = 0;
        optimal.clear();
        max_product(0, 0, 1);
        std::set<Mask> tried;
        for (const auto& anchors : optimal) {
            Mask used = 0;
            for (int i = 0; i < n; ++i) {
                bundles[i] = 1u << anchors[i];
                used |= bundles[i];
            }
            if (!fixed && !tried.insert(used).second) continue;
            if (try_partition(((1u << m) - 1) ^ used)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 5 || argc > 6) return 2;
    Instance p;
    p.n = std::atoi(argv[1]); p.m = std::atoi(argv[2]);
    p.fixed = (argc == 6 && std::string(argv[5]) == "fixed");
    int trials = std::atoi(argv[3]);
    if (p.n < 2 || p.n > MaxAgents || p.m < p.n || p.m > MaxGoods || trials < 1) return 2;
    std::mt19937 rng(static_cast<unsigned>(std::atoi(argv[4])));
    for (int t = 0; t < trials; ++t) {
        int base[MaxGoods];
        for (int g = 0; g < p.m; ++g) base[g] = 2 + (rng() % 15);
        for (int i = 0; i < p.n; ++i) {
            for (int g = 0; g < p.m; ++g) {
                int u = rng() % 30;
                switch (t % 5) {
                    case 0: p.value[i][g] = 1 + rng() % 40; break;
                    case 1: p.value[i][g] = base[g] * 3 + rng() % 12; break;
                    case 2: p.value[i][g] = 1 + (u < 10 ? 0 : u < 24 ? 10 : 40) + rng() % 4; break;
                    case 3: p.value[i][g] = 1 + (1u << (rng() % 6)); break;
                    default: p.value[i][g] = base[g] + rng() % 5; break;
                }
            }
        }
        if (p.has_extension()) continue;
        std::cout << "Obstruction on trial " << t + 1 << '\n';
        for (int i = 0; i < p.n; ++i) {
            for (int g = 0; g < p.m; ++g) std::cout << p.value[i][g] << ' ';
            std::cout << '\n';
        }
        return 0;
    }
    std::cout << trials << " checked EFX witnesses at " << p.n << " agents, " << p.m << " goods\n";
}
