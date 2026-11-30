// Exhaustive signed Mobius extrema in the classical separable pattern poset.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Code = std::uint64_t;
using Id = std::uint32_t;
using Value = std::int64_t;

struct Permutation {
    Code code;
    std::vector<Id> downset;
    std::vector<std::pair<Id, Value>> row;
};

static std::vector<int> decode(Code code) {
    std::vector<int> digits;
    for (; code != 0; code >>= 4) digits.push_back(code & 15);
    return digits;
}

static Code encode(const std::vector<int>& digits) {
    Code code = 0;
    for (int i = 0; i < int(digits.size()); ++i) code |= Code(digits[i]) << (4 * i);
    return code;
}

static bool avoids_new_patterns(const std::vector<int>& p, int at) {
    const int n = p.size();
    // Only four-element subsequences containing the inserted maximum need testing.
    for (int i = 0; i < at; ++i) {
        for (int j = at + 1; j < n; ++j) {
            for (int k = j + 1; k < n; ++k) {
                if (p[j] < p[i] && p[i] < p[k]) return false;  // 2413
            }
        }
        for (int j = i + 1; j < at; ++j) {
            for (int k = at + 1; k < n; ++k) {
                if (p[j] < p[k] && p[k] < p[i]) return false;  // 3142
            }
        }
    }
    return true;
}

static Code deletion(const std::vector<int>& p, int at) {
    Code code = 0;
    int pos = 0;
    for (int i = 0; i < int(p.size()); ++i) {
        if (i == at) continue;
        code |= Code(p[i] - (p[i] > p[at])) << (4 * pos++);
    }
    return code;
}

static Value binomial(int n, int k) {
    Value r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - i + 1) / i;
    return r;
}

static std::string show(Code code) {
    std::string answer;
    for (int value : decode(code)) {
        if (!answer.empty()) answer += ' ';
        answer += std::to_string(value);
    }
    return answer;
}

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : 10;
    if (argc > 2 || limit < 1 || limit > 12) return 2;
    const std::vector<Id> known_counts = {0, 1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446};
    std::vector<Permutation> permutations;
    // Only upper ranks below the last need to be retained for subsequent recurrences.
    Id count = 0;
    for (int n = 1; n < limit; ++n) count += known_counts[n];
    permutations.reserve(count);
    std::vector<Id> marks(count + 1);
    std::vector<Value> sums(count + 1);
    std::unordered_map<Code, Id> previous_ids;
    std::vector<Code> codes = {1};
    Id stamp = 0;

    std::cout << "n,upper_count,interval_count,signed_max,signed_min,absolute_max,formula,max_lower,max_upper\n";
    for (int n = 1; n <= limit; ++n) {
        assert(codes.size() == known_counts[n]);
        std::unordered_map<Code, Id> current_ids;
        Value signed_max = std::numeric_limits<Value>::min();
        Value signed_min = std::numeric_limits<Value>::max();
        std::uint64_t intervals = 0;
        std::pair<Code, Code> witness{};
        for (Code code : codes) {
            ++stamp;
            auto p = decode(code);
            std::vector<Id> ideal;
            if (n > 1) {
                for (int i = 0; i < n; ++i) {
                    Id immediate = previous_ids.at(deletion(p, i));
                    for (Id t : permutations[immediate].downset) {
                        if (marks[t] == stamp) continue;
                        marks[t] = stamp;
                        sums[t] = 0;
                        ideal.push_back(t);
                    }
                }
            }

            for (Id t : ideal) {
                for (const auto& [s, mu] : permutations[t].row) sums[s] -= mu;
            }
            intervals += ideal.size() + 1;
            if (signed_max < 1) {
                signed_max = 1;
                witness = {code, code};
            }
            signed_min = std::min<Value>(signed_min, 1);
            std::vector<std::pair<Id, Value>> row;
            for (Id s : ideal) {
                Value mu = sums[s];
                if (n < limit && mu != 0) row.emplace_back(s, mu);
                if (mu > signed_max) {
                    signed_max = mu;
                    witness = {permutations[s].code, code};
                }
                signed_min = std::min(signed_min, mu);
            }
            if (n < limit) {
                Id own = permutations.size();
                current_ids.emplace(code, own);
                ideal.push_back(own);
                row.emplace_back(own, 1);
                permutations.push_back({code, std::move(ideal), std::move(row)});
            }
        }
        Value formula = 1;
        for (int k = 1; 2 * k <= n - 1; ++k) formula = std::max(formula, binomial(n - 1 - k, k));
        std::cout << n << ',' << codes.size() << ',' << intervals << ',' << signed_max << ','
                  << signed_min << ',' << std::max(-signed_min, signed_max) << ',' << formula << ','
                  << show(witness.first) << ',' << show(witness.second) << std::endl;
        if (n == limit) break;

        std::vector<Code> next;
        next.reserve(known_counts[n + 1]);
        for (Code code : codes) {
            auto p = decode(code);
            for (int i = 0; i <= n; ++i) {
                auto inserted = p;
                inserted.insert(inserted.begin() + i, n + 1);
                if (avoids_new_patterns(inserted, i)) next.push_back(encode(inserted));
            }
        }
        previous_ids = std::move(current_ids);
        codes = std::move(next);
    }
}
