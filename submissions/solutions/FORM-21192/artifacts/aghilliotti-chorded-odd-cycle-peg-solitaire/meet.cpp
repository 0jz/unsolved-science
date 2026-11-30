#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>

using Board = std::array<bool, 19>;
using Layer = std::set<Board>;
using Graph = std::array<std::vector<unsigned>, 19>;

Graph graph() {
    Graph adj;
    for (unsigned v = 0; v < 19; ++v) {
        adj[v].push_back((v + 1) % 19);
        adj[v].push_back((v + 18) % 19);
    }
    adj[0].push_back(8);
    adj[8].push_back(0);
    return adj;
}

Layer step(const Layer& current, const Graph& adj) {
    Layer next;
    for (const Board& board : current) {
        for (unsigned via = 0; via < 19; ++via) {
            if (!board[via]) continue;
            for (unsigned from : adj[via]) {
                if (!board[from]) continue;
                for (unsigned to : adj[via]) {
                    if (board[to]) continue;
                    Board jumped = board;
                    jumped[from] = jumped[via] = false;
                    jumped[to] = true;
                    next.insert(jumped);
                }
            }
        }
    }
    return next;
}

std::size_t count_meeting(const Graph& adj, unsigned hole) {
    Board start;
    start.fill(true);
    start[hole] = false;
    Layer a{start}, b;
    for (unsigned target = 0; target < 19; ++target) {
        Board complemented_target;
        complemented_target.fill(true);
        complemented_target[target] = false;
        b.insert(complemented_target);
    }
    // Eight real jumps from 18 pegs give 10. Nine real jumps from
    // the complements of the goals give 9, whose complements have 10.
    for (unsigned i = 0; i < 8; ++i) a = step(a, adj);
    for (unsigned i = 0; i < 9; ++i) b = step(b, adj);
    std::size_t matches = 0;
    for (const Board& board : b) {
        Board complemented;
        std::transform(board.begin(), board.end(), complemented.begin(),
                       [](bool peg) { return !peg; });
        matches += a.contains(complemented);
    }
    std::cout << "hole " << hole << ": " << a.size() << " opposite "
              << b.size() << ", matches " << matches << std::endl;
    return matches;
}

int main() {
    const Graph adj = graph();
    assert(count_meeting(adj, 8) > 0);
    assert(count_meeting(adj, 9) == 0);
    assert(count_meeting(adj, 18) == 0);
}
