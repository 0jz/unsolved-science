// Exact search for Burstein et al., Conjecture 30.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = uint64_t;
using Mask = unsigned;
constexpr int max_n = 14;
constexpr Word repeated_one = 0x1111111111111111ULL;

Word digits_mask(int n) { return (Word(1) << (4 * n)) - 1; }
Word complement(Word word, int n) { return (repeated_one & digits_mask(n)) * (n - 1) - word; }
int digit(Word word, int i) { return (word >> (4 * i)) & 15; }

Word inverse(Word word, int n) {
    Word result = 0;
    for (int i = 0; i < n; ++i) result |= Word(i) << (4 * digit(word, i));
    return result;
}

Word reverse_complement(Word word, int n) {
    Word result = 0;
    for (int i = 0; i < n; ++i) result = (result << 4) | (n - 1 - digit(word, i));
    return result;
}

bool canonical(Word word, int n) {
    const Word inv = inverse(word, n);
    return word <= inv && word <= reverse_complement(word, n) && word <= reverse_complement(inv, n);
}

std::string show(Word word, int n) {
    std::string result;
    for (int i = 0; i < n; ++i) {
        if (i) result += ':';
        result += std::to_string(digit(word, i) + 1);
    }
    return result;
}

struct Embedding { Mask mask; int sign; };

class Interpreter {
    std::array<int, max_n> values{};
    std::array<std::vector<Embedding>, max_n> state;
    int n;

    // Process the children of a covered node. Each direct (respectively,
    // skew) cut is a prefix whose values are lowest (respectively, highest).
    void normal(int begin, int length, int low, bool direct, int depth) {
        auto& choices = state[depth];
        choices.clear();
        choices.push_back({0, 1});
        int child_begin = begin;
        int child_low = values[begin];
        int child_high = values[begin];
        int previous_length = 0;
        Word previous_pattern = 0;
        for (int end = begin + 1; end <= begin + length; ++end) {
            child_low = std::min(child_low, values[end - 1]);
            child_high = std::max(child_high, values[end - 1]);
            const bool cut = direct ? child_high == low + end - begin - 1
                                    : child_low == low + length - (end - begin);
            if (!cut) continue;
            const int size = end - child_begin;
            Word pattern = 0;
            for (int i = child_begin; i < end; ++i) {
                pattern |= Word(values[i] - child_low) << (4 * (i - child_begin));
            }
            const bool leader = previous_length != size || previous_pattern != pattern;
            previous_length = size;
            previous_pattern = pattern;
            auto& child = state[depth + 1];
            if (size == 1) {
                child.clear();
                child.push_back({1U << child_begin, 1});
                if (leader) child.push_back({0, -1});
            } else {
                normal(child_begin, size, child_low, !direct, depth + 1);
                if (!leader) child.push_back({0, 1});
            }
            const std::size_t before = choices.size();
            choices.resize(before * child.size());
            // Fill backward so each original entry is read before overwrite.
            for (std::size_t p = before; p-- > 0;) {
                const auto existing = choices[p];
                for (std::size_t j = 0; j < child.size(); ++j) {
                    choices[p * child.size() + j] = {
                        existing.mask | child[j].mask, existing.sign * child[j].sign};
                }
            }
            child_begin = end;
            if (end < begin + length) child_low = child_high = values[end];
        }
        if (child_begin != begin + length) throw std::runtime_error("Invalid separating tree");
    }

public:
    explicit Interpreter(int size) : n(size) {}

    bool evaluate(Word permutation, std::unordered_map<Word, int>& result, int threshold) {
        for (int i = 0; i < n; ++i) values[i] = digit(permutation, i);
        normal(0, n, 0, true, 0);
        result.clear();
        std::array<bool, max_n + 1> eligible{};
        if (threshold > 1) {
            std::array<std::array<int, max_n + 1>, 2> by_length{};
            for (const auto [mask, sign] : state[0]) ++by_length[sign > 0][__builtin_popcount(mask)];
            for (int length = 1; length <= n; ++length) {
                eligible[length] = std::max(by_length[0][length], by_length[1][length]) >= threshold;
            }
            if (std::none_of(eligible.begin(), eligible.end(), [](bool keep) { return keep; })) return false;
        } else {
            eligible.fill(true);
        }
        for (const auto [mask, sign] : state[0]) {
            if (!mask) throw std::runtime_error("Empty embedding at nonleaf root");
            if (!eligible[__builtin_popcount(mask)]) continue;
            Mask selected_values = 0;
            for (Mask positions = mask; positions; positions &= positions - 1) {
                selected_values |= 1U << values[__builtin_ctz(positions)];
            }
            Word standard = 0;
            int position = 0;
            for (Mask positions = mask; positions; positions &= positions - 1) {
                const unsigned lower = (1U << values[__builtin_ctz(positions)]) - 1;
                standard |= Word(__builtin_popcount(selected_values & lower)) << (4 * position++);
            }
            standard |= Word(1) << (4 * position);
            result[standard] += sign;
        }
        return true;
    }
};

uint64_t binom(int n, int k) {
    uint64_t ans = 1;
    for (int i = 0; i < k; ++i) ans = ans * (n - i) / (i + 1);
    return ans;
}

void census(int n, const std::vector<Word>& direct, bool prune) {
    Interpreter interpreter(n);
    std::unordered_map<Word, int> values;
    Word witness = 0, bottom = 0;
    int maximum = 0, maximum_abs = 0;
    uint64_t orbits = 0, pruned = 0, tied_tops = 0;
    uint64_t predicted = 0;
    for (int k = 0; 2 * k <= n - 1; ++k) predicted = std::max(predicted, binom(n - 1 - k, k));
    const int threshold = prune ? predicted : 0;
    for (Word permutation : direct) {
        if (!canonical(permutation, n)) continue;
        ++orbits;
        if (!interpreter.evaluate(permutation, values, threshold)) {
            ++pruned;
            continue;
        }
        int top_max = 0;
        for (const auto& [key, value] : values) {
            top_max = std::max(top_max, value);
            maximum_abs = std::max(maximum_abs, std::abs(value));
            if (value <= maximum) continue;
            maximum = value;
            tied_tops = 0;
            witness = permutation;
            bottom = key;
        }
        tied_tops += top_max == maximum;
    }
    int size = 0;
    for (Word key = bottom; key > 1; key >>= 4) ++size;
    if (maximum < threshold || maximum_abs < threshold) throw std::runtime_error("No extremal witness found");
    std::cout << n << ',' << 2*direct.size() << ',' << orbits << ',' << pruned << ','
              << maximum << ',' << maximum_abs << ',' << predicted << ',' << tied_tops << ','
              << show(bottom, size) << ',' << show(witness, n) << std::endl;
}

int main(int argc, char** argv) {
    const int limit = argc >= 2 ? std::stoi(argv[1]) : 12;
    const bool prune = argc != 3 || std::string(argv[2]) != "--no-prune";
    if (argc > 3 || (argc == 3 && prune) || limit < 2 || limit > max_n) return 2;
    std::array<std::vector<Word>, max_n + 1> direct;
    direct[1].push_back(0);
    std::cout << "n,separable_tops,top_orbits,pruned_top_orbits,max_mu,max_abs_mu,predicted,tied_top_orbits,witness_lower,witness_upper" << std::endl;
    for (int n = 2; n <= limit; ++n) {
        for (int first = 1; first < n; ++first) {
            const int rest = n - first;
            const Word increment = first * (repeated_one & digits_mask(rest));
            for (Word initial : direct[first]) {
                // The unique first sum-indecomposable block is a singleton or skew.
                const Word left = complement(initial, first);
                for (Word suffix : direct[rest]) {
                    direct[n].push_back(left | ((suffix + increment) << (4 * first)));
                    if (rest > 1) direct[n].push_back(left | ((complement(suffix, rest) + increment) << (4 * first)));
                }
            }
        }
        census(n, direct[n], prune);
    }
}
