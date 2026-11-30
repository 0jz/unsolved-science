#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Edge = std::array<int, 2>;

std::vector<Edge> cycle_edges(const std::vector<int>& cycle) {
    std::vector<Edge> edges;
    for (std::size_t index = 0; index < cycle.size(); ++index) {
        const int u = cycle[index];
        const int v = cycle[(index + 1) % cycle.size()];
        edges.push_back({std::min(u, v), std::max(u, v)});
    }
    return edges;
}

struct Counts {
    int64_t coefficient = 0;
    uint64_t colorings = 0;
};

class SignedColorings {
    std::vector<std::vector<int>> earlier_neighbors;
    std::vector<int> colors;
    Counts counts;

    void visit(int vertex, int sign) {
        if (vertex == static_cast<int>(colors.size())) {
            counts.coefficient += 6 * sign;
            counts.colorings += 6;
            return;
        }
        unsigned used = 0;
        for (const int neighbor : earlier_neighbors[vertex]) {
            used |= 1U << colors[neighbor];
        }
        for (int color = 0; color < 3; ++color) {
            if ((used & (1U << color)) != 0) continue;
            colors[vertex] = color;
            int next_sign = sign;
            for (const int neighbor : earlier_neighbors[vertex]) {
                if ((color - colors[neighbor] + 3) % 3 == 2) next_sign = -next_sign;
            }
            visit(vertex + 1, next_sign);
        }
    }

public:
    SignedColorings(int n, const std::vector<Edge>& edges) : earlier_neighbors(n), colors(n) {
        for (const auto [u, v] : edges) earlier_neighbors[v].push_back(u);
        // Global color permutation lets us fix c(0)=0 and c(1)=1. For each
        // edge {0,1} the initial factor is positive. The first cycle has it.
        colors[0] = 0;
        colors[1] = 1;
        visit(2, n % 2 == 0 ? 1 : -1);
    }

    Counts result() const { return counts; }
};

int64_t direct_coefficient(const std::vector<Edge>& edges, int index,
                           std::vector<int>& powers, int sign) {
    if (index == static_cast<int>(edges.size())) {
        // All exponents are at most 2 and the total degree is 2n.
        return sign;
    }
    const auto [u, v] = edges[index];
    int64_t total = 0;
    if (powers[u] < 2) {
        ++powers[u];
        total += direct_coefficient(edges, index + 1, powers, sign);
        --powers[u];
    }
    if (powers[v] < 2) {
        ++powers[v];
        total += direct_coefficient(edges, index + 1, powers, -sign);
        --powers[v];
    }
    return total;
}

struct Histogram {
    // Indexed by absolute coefficient and whether any proper coloring exists.
    std::map<std::pair<int64_t, bool>, uint64_t> values;
    void add(Counts counts) {
        const auto magnitude = counts.coefficient < 0 ? -counts.coefficient : counts.coefficient;
        ++values[{magnitude, counts.colorings != 0}];
    }
};

void enumerate(int n) {
    std::vector<int> cycle(n);
    std::iota(cycle.begin(), cycle.end(), 0);
    const auto first = cycle_edges(cycle);
    std::array<Histogram, 2> by_simplicity;
    std::array<unsigned, 2> checked_count{};
    do {
        // Fix vertex 0 and take one representative from each reversal pair.
        if (cycle[1] >= cycle.back()) continue;
        auto edges = first;
        const auto second = cycle_edges(cycle);
        edges.insert(edges.end(), second.begin(), second.end());
        std::sort(edges.begin(), edges.end());
        const bool simple = std::adjacent_find(edges.begin(), edges.end()) == edges.end();
        const Counts counts = SignedColorings(n, edges).result();
        if (n <= 8 || checked_count[simple] < 100) {
            std::vector<int> powers(n, 0);
            if (direct_coefficient(edges, 0, powers, 1) != counts.coefficient) {
                throw std::runtime_error("Signed coloring and direct expansion disagree");
            }
            ++checked_count[simple];
        }
        by_simplicity[simple].add(counts);
    } while (std::next_permutation(cycle.begin() + 1, cycle.end()));

    for (int simple = 0; simple <= 1; ++simple) {
        for (const auto& [key, frequency] : by_simplicity[simple].values) {
            const auto [absolute_coefficient, colorable] = key;
            std::cout << n << ',' << simple << ',' << absolute_coefficient << ','
                      << colorable << ',' << frequency << '\n';
        }
    }
}

int main(int argc, char** argv) {
    const int minimum = argc >= 2 ? std::stoi(argv[1]) : 3;
    const int maximum = argc >= 3 ? std::stoi(argv[2]) : 12;
    if (argc > 3 || minimum < 3 || minimum > maximum || maximum > 12) {
        std::cerr << "Usage: at_exact [min_n=3] [max_n=12], with 3 <= min_n <= max_n <= 12\n";
        return 2;
    }
    std::cout << "vertices,simple,absolute_coefficient,three_colorable,frequency\n";
    for (int n = minimum; n <= maximum; ++n) enumerate(n);
}
