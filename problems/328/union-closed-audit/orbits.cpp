// Enumerate isomorphism orbits of labeled graphs and unions within each orbit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
using Lookup = std::array<std::array<Mask, 256>, 3>;

int main(int argc, char** argv) {
    const int vertices = argc >= 2 ? std::stoi(argv[1]) : 0;
    const bool swaps_only = argc == 3 && std::string(argv[2]) == "swaps";
    if (vertices < 3 || vertices > 7) throw std::invalid_argument("specify 3 through 7 vertices");
    const int dimension = vertices * (vertices - 1) / 2;
    const Mask count = Mask{1} << dimension;
    std::vector<std::pair<int, int>> edges;
    int edge_id[7][7]{};
    for (int a = 0; a < vertices; ++a)
        for (int b = a + 1; b < vertices; ++b) {
            edge_id[a][b] = edge_id[b][a] = edges.size();
            edges.emplace_back(a, b);
        }

    std::vector<Lookup> permutations(vertices - 1);
    for (int swap = 0; swap < vertices - 1; ++swap) {
        auto permute = [swap](int i) { return i == swap ? i + 1 : i == swap + 1 ? i - 1 : i; };
        for (int block = 0; block < 3; ++block)
            for (int pattern = 0; pattern < 256; ++pattern) {
                Mask image = 0;
                for (int bit = 0; bit < 8 && 8 * block + bit < dimension; ++bit) {
                    if (!(pattern & (1 << bit))) continue;
                    const auto [a, b] = edges[8 * block + bit];
                    image |= Mask{1} << edge_id[permute(a)][permute(b)];
                }
                permutations[swap][block][pattern] = image;
            }
    }

    std::vector<int> orbit_of(count, -1);
    std::vector<std::vector<Mask>> orbits;
    for (Mask base = 0; base < count; ++base) {
        if (orbit_of[base] >= 0) continue;
        const int id = orbits.size();
        orbits.emplace_back(1, base);
        auto& current = orbits.back();
        orbit_of[base] = id;
        for (std::size_t i = 0; i < current.size(); ++i) {
            const Mask mask = current[i];
            for (const auto& perm : permutations) {
                const Mask image = perm[0][mask & 255] | perm[1][(mask >> 8) & 255] | perm[2][mask >> 16];
                if (orbit_of[image] == -1) {
                    orbit_of[image] = id;
                    current.push_back(image);
                }
            }
        }
    }

    // Every pair of isomorphic graphs can be relabeled to (base, member).
    for (int id = 0; id < int(orbits.size()); ++id) {
        const auto& orbit = orbits[id];
        const Mask base = orbit[0];
        std::vector<int> targets;
        if (!swaps_only) {
            for (const Mask member : orbit) targets.push_back(orbit_of[base | member]);
        } else {
            for (int i = 0; i < vertices; ++i)
                for (int j = i + 1; j < vertices; ++j) {
                    Mask image = 0;
                    auto swap = [i,j](int a) { return a == i ? j : a == j ? i : a; };
                    for (int e = 0; e < dimension; ++e) if (base & (Mask{1} << e)) {
                        const auto [a,b] = edges[e];
                        image |= Mask{1} << edge_id[swap(a)][swap(b)];
                    }
                    targets.push_back(orbit_of[base | image]);
                }
        }
        std::sort(targets.begin(), targets.end());
        targets.erase(std::unique(targets.begin(), targets.end()), targets.end());
        std::cout << base << ' ' << orbit.size();
        for (const int next : targets) if (next != id) std::cout << ' ' << next;
        std::cout << '\n';
    }
}
