#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int max_cells = 15;
constexpr int stride = 2 * max_cells + 5;
constexpr int board_size = stride * stride;
constexpr int anchor = board_size / 2;
constexpr std::array<int, 6> neighbors = {1, stride, stride - 1, -1, -stride, 1 - stride};
constexpr std::array<std::array<int, 3>, 5> prototypes = {{
    {0, 1, 2}, {0, stride, 2 * stride}, {0, stride - 1, 2 * (stride - 1)},
    {0, 1, stride}, {0, -1, -stride}
}};

using Mask = unsigned;
using Tiling = std::vector<Mask>;
struct Stats {
    uint64_t regions = 0;
    uint64_t simply_connected = 0;
    uint64_t tilable = 0;
    uint64_t nontrivial = 0;
    uint64_t disconnected = 0;
    uint64_t holed_disconnected = 0;
    uint64_t max_tilings = 0;
};

class Enumeration {
    // 0: available, 1: in the shape, 2: frontier or skipped at this level.
    std::array<int, board_size> state{};
    std::array<Mask, board_size> ids{};
    std::vector<int> cells;
    std::array<Stats, max_cells + 1> stats{};
    int limit;

    bool simply_connected() const {
        int paired_edges = 0;
        int shared_corners = 0;
        for (int cell : cells) {
            for (int i = 0; i < 3; ++i) paired_edges += state[cell + neighbors[i]] == 1;
            shared_corners += state[cell + 1] == 1 && state[cell + stride] == 1;
            shared_corners += state[cell + 1] == 1 && state[cell + 1 - stride] == 1;
        }
        return static_cast<int>(cells.size()) - paired_edges + shared_corners == 1;
    }

    void covers(const std::vector<std::vector<Mask>>& placements, Mask uncovered,
                Tiling& partial, std::vector<Tiling>& all) const {
        if (uncovered == 0) {
            auto sorted = partial;
            std::sort(sorted.begin(), sorted.end());
            all.push_back(sorted);
            return;
        }
        int cell = __builtin_ctz(uncovered);
        for (Mask tile : placements[cell]) {
            if ((tile & uncovered) != tile) continue;
            partial.push_back(tile);
            covers(placements, uncovered ^ tile, partial, all);
            partial.pop_back();
        }
    }

    std::vector<Tiling> tilings() {
        std::vector<std::vector<Mask>> placements(cells.size());
        for (std::size_t i = 0; i < cells.size(); ++i) ids[cells[i]] = 1U << i;
        for (std::size_t i = 0; i < cells.size(); ++i) {
            for (const auto& prototype : prototypes) {
                for (int origin : prototype) {
                    // Select which cell of the prototype covers cells[i].
                    Mask tile = 0;
                    for (int offset : prototype) tile |= ids[cells[i] + offset - origin];
                    if (__builtin_popcount(tile) == 3) placements[i].push_back(tile);
                }
            }
        }
        Tiling partial;
        std::vector<Tiling> all;
        covers(placements, (1U << cells.size()) - 1, partial, all);
        for (int cell : cells) ids[cell] = 0;
        return all;
    }

    static bool is_flip(const Tiling& from, const Tiling& to) {
        int shared = 0;
        for (Mask tile : from) shared += std::binary_search(to.begin(), to.end(), tile);
        return shared + 2 == static_cast<int>(from.size());
    }

    static bool connected(const std::vector<Tiling>& all) {
        std::vector<bool> discovered(all.size(), false);
        std::vector<std::size_t> todo = {0};
        discovered[0] = true;
        for (std::size_t index = 0; index < todo.size(); ++index) {
            for (std::size_t next = 0; next < all.size(); ++next) {
                if (!discovered[next] && is_flip(all[todo[index]], all[next])) {
                    todo.push_back(next);
                    discovered[next] = true;
                }
            }
        }
        return todo.size() == all.size();
    }

    void analyze(int n) {
        auto& counts = stats[n];
        const bool hole_free = simply_connected();
        counts.simply_connected += hole_free;
        std::array<int, 3> color_counts{};
        for (int cell : cells) {
            // The board column and row are axial coordinates.
            const int color = (cell % stride - cell / stride + 3 * stride) % 3;
            ++color_counts[color];
        }
        if (color_counts[0] != n / 3 || color_counts[1] != n / 3 || color_counts[2] != n / 3) return;
        const auto all = tilings();
        if (all.empty()) return;
        counts.tilable += hole_free;
        counts.nontrivial += hole_free && all.size() > 1;
        if (hole_free) counts.max_tilings = std::max<uint64_t>(counts.max_tilings, all.size());
        if (connected(all)) return;
        if (hole_free) {
            ++counts.disconnected;
            std::cerr << "Disconnected " << n << "-cell region:";
            for (int cell : cells) {
                std::cerr << ' ' << cell % stride - anchor % stride << ',' << cell / stride - anchor / stride;
            }
            std::cerr << '\n';
        } else {
            ++counts.holed_disconnected;
        }
    }

    void grow(std::vector<int> frontier) {
        const int n = static_cast<int>(cells.size());
        ++stats[n].regions;
        if (n % 3 == 0) analyze(n);
        if (n == limit) return;
        while (!frontier.empty()) {
            const int cell = frontier.back();
            frontier.pop_back();
            cells.push_back(cell);
            state[cell] = 1;
            const std::size_t old_size = frontier.size();
            for (int offset : neighbors) {
                const int adj = cell + offset;
                if (adj <= anchor || state[adj] != 0) continue;
                state[adj] = 2;
                frontier.push_back(adj);
            }
            grow(frontier);
            while (frontier.size() > old_size) {
                state[frontier.back()] = 0;
                frontier.pop_back();
            }
            state[cell] = 2;
            cells.pop_back();
        }
    }

public:
    explicit Enumeration(int cells_limit) : limit(cells_limit) {}

    void run() {
        state[anchor] = 1;
        cells.push_back(anchor);
        std::vector<int> frontier;
        for (int i = 0; i < 3; ++i) {
            frontier.push_back(anchor + neighbors[i]);
            state[frontier.back()] = 2;
        }
        grow(frontier);
        std::cout << "cells,fixed_regions,simply_connected,tilable_simply_connected,"
                     "simply_connected_multiple_tilings,simply_connected_disconnected_flips,"
                     "holed_disconnected_flips,simply_connected_max_tilings\n";
        for (int n = 1; n <= limit; ++n) {
            const auto& c = stats[n];
            std::cout << n << ',' << c.regions;
            if (n % 3 == 0) {
                std::cout << ',' << c.simply_connected << ',' << c.tilable << ',' << c.nontrivial
                          << ',' << c.disconnected << ',' << c.holed_disconnected << ',' << c.max_tilings;
            } else {
                std::cout << ",,,,,,";
            }
            std::cout << '\n';
        }
    }
};

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : max_cells;
    if (argc > 2 || limit < 1 || limit > max_cells) throw std::runtime_error("Choose a size from 1 to 15");
    Enumeration(limit).run();
}
