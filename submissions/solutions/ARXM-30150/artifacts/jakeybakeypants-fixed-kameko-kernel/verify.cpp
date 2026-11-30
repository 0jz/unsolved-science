#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

using Exp = std::array<int, 5>;
using Vector = std::vector<int>;

template<class F>
void compositions(Exp& a, int i, int left, const F& f) {
    if (i == 4) {
        a[i] = left;
        f(a);
        return;
    }
    for (int v = 0; v <= left; ++v) {
        a[i] = v;
        compositions(a, i+1, left-v, f);
    }
}

template<class F>
void square_terms(const Exp& a, Exp& b, int i, int left, const F& f) {
    if (i == 4) {
        if ((left & a[i]) == left) {
            b[i] = a[i] + left;
            f(b);
        }
        return;
    }
    for (int v = a[i]; ; v = (v-1) & a[i]) {
        if (v <= left) {
            b[i] = a[i] + v;
            square_terms(a, b, i+1, left-v, f);
        }
        if (v == 0) break;
    }
}

uint32_t binary_weight(const Exp& a) {
    uint32_t w = 0;
    for (int j = 0; j < 6; ++j) {
        int count = 0;
        for (int e : a) count += (e >> j) & 1;
        w = (w << 3) | count;
    }
    return w;
}

uint32_t key(const Exp& a) {
    uint32_t k = 0;
    for (int x : a) k = (k<<6) | x;
    return k;
}

void xor_sorted(Vector& a, const Vector& b, Vector& scratch) {
    scratch.clear();
    std::set_symmetric_difference(a.begin(), a.end(), b.begin(), b.end(),
                                  std::back_inserter(scratch));
    a.swap(scratch);
}

// Terms of (g + 1)x for the five-cycle, swap (1 2), and x1 -> x1 + x2.
template<class F>
void action_terms(const Exp& x, int g, const F& f) {
    Exp y = x;
    if (g == 0) {
        std::rotate(y.begin(), y.begin()+1, y.end());
    } else if (g == 1) {
        std::swap(y[0], y[1]);
    } else {
        for (int t = x[0]; t > 0; t = (t-1) & x[0]) {
            y[0] = x[0]-t;
            y[1] = x[1]+t;
            f(y);
        }
        return;
    }
    if (x != y) {
        f(x);
        f(y);
    }
}

struct Quotient {
    std::vector<Exp> monomials;
    std::unordered_map<uint32_t, int> indices;
    std::vector<Vector> pivots;
    Vector survivors;
    Vector quotient_index;

    explicit Quotient(int n, bool weight_order) {
        assert(0 <= n && n < 64);
        Exp a;
        compositions(a, 0, n, [&](const Exp& x) {
            monomials.push_back(x);
        });
        if (weight_order) {
            std::sort(monomials.begin(), monomials.end(), [](const Exp& x, const Exp& y) {
                auto wx = binary_weight(x), wy = binary_weight(y);
                return wx == wy ? x < y : wx < wy;
            });
        }
        for (std::size_t i = 0; i < monomials.size(); ++i) indices.emplace(key(monomials[i]), i);
        pivots.resize(monomials.size());
        quotient_index.resize(monomials.size(), -1);
        Vector scratch, column;
        for (int s = 1; 2*s <= n; s *= 2) {
            compositions(a, 0, n-s, [&](const Exp& x) {
                Exp b;
                column.clear();
                square_terms(x, b, 0, s, [&](const Exp& y) {
                    column.push_back(index(y));
                });
                std::sort(column.begin(), column.end());
                while (!column.empty()) {
                    auto& pivot = pivots[column.back()];
                    if (pivot.empty()) {
                        pivot.swap(column);
                        break;
                    }
                    xor_sorted(column, pivot, scratch);
                }
            });

        }
        for (std::size_t i = 0; i < pivots.size(); ++i) {
            if (pivots[i].empty()) {
                quotient_index[i] = survivors.size();
                survivors.push_back(i);
            }
        }
    }

    int index(const Exp& x) const { return indices.at(key(x)); }

    Vector reduce(Vector column) const {
        Vector scratch, survivors_in_column;
        while (!column.empty()) {
            int i = column.back();
            const auto& pivot = pivots[i];
            if (pivot.empty()) {
                survivors_in_column.push_back(quotient_index[i]);
                column.pop_back();
            } else {
                xor_sorted(column, pivot, scratch);
            }
        }
        std::reverse(survivors_in_column.begin(), survivors_in_column.end());
        return survivors_in_column;
    }

    Vector action(const Exp& x, int g) const {
        Vector column;
        action_terms(x, g, [&](const Exp& y) { column.push_back(index(y)); });
        std::sort(column.begin(), column.end());
        return reduce(std::move(column));
    }
};

class BinaryBasis {
    using Bits = std::vector<uint64_t>;
    std::vector<Bits> pivots;
    const int words;
public:
    explicit BinaryBasis(int rows) : pivots(rows), words((rows+63)/64) {}

    Bits column() const { return Bits(words); }
    static void flip(Bits& col, int row) { col[row/64] ^= UINT64_C(1) << (row%64); }

    bool insert(Bits col, Vector* used_pivots = nullptr, int* new_pivot = nullptr) {
        for (int j = words-1; j >= 0; --j) {
            while (col[j]) {
                const int i = 64*j + 63 - __builtin_clzll(col[j]);
                auto& pivot = pivots[i];
                if (pivot.empty()) {
                    col.resize(j+1);
                    pivot.swap(col);
                    if (new_pivot) *new_pivot = i;
                    return true;
                }
                if (used_pivots) used_pivots->push_back(i);
                for (int k = 0; k <= j; ++k) col[k] ^= pivot[k];
            }
        }
        return false;
    }

    Vector reduce(Bits col) const {
        Vector result;
        for (int j = words-1; j >= 0; --j) {
            while (col[j]) {
                const int i = 64*j + 63 - __builtin_clzll(col[j]);
                const auto& pivot = pivots[i];
                if (pivot.empty()) {
                    result.push_back(i);
                    flip(col, i);
                } else {
                    for (int k = 0; k <= j; ++k) col[k] ^= pivot[k];
                }
            }
        }
        std::reverse(result.begin(), result.end());
        return result;
    }

    Vector free_rows() const {
        Vector result;
        for (std::size_t i = 0; i < pivots.size(); ++i) {
            if (pivots[i].empty()) result.push_back(i);
        }
        return result;
    }
};

int parity(const Exp& x) {
    int mask = 0;
    for (int i = 0; i < 5; ++i) mask |= (x[i]&1) << i;
    return mask;
}

Exp half(Exp x) {
    for (int& e : x) e /= 2;
    return x;
}

Exp lift(Exp x, int mask) {
    for (int i = 0; i < 5; ++i) x[i] = 2*x[i]+((mask>>i)&1);
    return x;
}

std::vector<Vector> all_normal_forms(const Quotient& q) {
    std::vector<Vector> nf(q.monomials.size());
    Vector buffer;
    for (std::size_t i = 0; i < nf.size(); ++i) {
        const auto& pivot = q.pivots[i];
        if (pivot.empty()) {
            nf[i] = {q.quotient_index[i]};
        } else {
            for (int j : pivot) if (j != static_cast<int>(i)) xor_sorted(nf[i], nf[j], buffer);
        }
    }
    return nf;
}

int one_odd_residual_rank(const Quotient& q23) {
    const auto nf23 = all_normal_forms(q23);
    const int dim23 = q23.survivors.size();
    BinaryBasis basis(5*dim23);
    int rank = 0;
    Exp a;
    compositions(a, 0, 22, [&](const Exp& y) {
        for (int i = 0; i < 5; ++i) {
            for (int j = i+1; j < 5; ++j) {
                auto column = basis.column();
                Exp yi = y, yj = y;
                ++yi[i];
                ++yj[j];
                for (int k : nf23[q23.index(yi)]) BinaryBasis::flip(column, j*dim23+k);
                for (int k : nf23[q23.index(yj)]) BinaryBasis::flip(column, i*dim23+k);
                rank += basis.insert(std::move(column));
            }
        }
    });
    return rank;
}

struct Degree47 {
    const Quotient& q21;
    const Quotient& q22;
    const std::vector<Vector> nf22;
    const int dim22, offset;
    std::vector<int> masks;
    std::array<int, 32> block{};
    BinaryBasis basis;

    Degree47(const Quotient& q21_, const Quotient& q22_)
        : q21(q21_), q22(q22_), nf22(all_normal_forms(q22)),
          dim22(q22.survivors.size()), offset(10*dim22), basis(offset+q21.monomials.size()) {
        for (int mask = 0; mask < 32; ++mask) {
            if (__builtin_popcount(mask) == 3) {
                block[mask] = masks.size();
                masks.push_back(mask);
            }
        }

        Exp a;
        // The all-odd inputs contribute a top term in P_21 and cross terms
        // in the ten three-odd sectors. Preserve those two parts together.
        for (int q = 1; 4*q <= 47; q *= 2) {
            compositions(a, 0, 21-q, [&](const Exp& y) {
                auto column = basis.column();
                Exp z;
                square_terms(y, z, 0, q, [&](const Exp& target) {
                    BinaryBasis::flip(column, offset+q21.index(target));
                });
                square_terms(y, z, 0, q-1, [&](const Exp& target) {
                    for (int i = 0; i < 5; ++i) {
                        for (int j = i+1; j < 5; ++j) {
                            Exp changed = target;
                            ++changed[i];
                            ++changed[j];
                            add_lower(column, 31^(1<<i)^(1<<j), changed);
                        }
                    }
                });
                basis.insert(std::move(column));
            });

        }

        compositions(a, 0, 21, [&](const Exp& y) {
            for (int i = 0; i < 5; ++i) {
                auto column = basis.column();
                const int mask = 31^(1<<i);
                for (int j = 0; j < 5; ++j) {
                    if (i == j) continue;
                    Exp changed = y;
                    ++changed[j];
                    add_lower(column, mask^(1<<j), changed);
                }
                basis.insert(std::move(column));
            }
        });

    }

    void add_lower(std::vector<uint64_t>& column, int mask, const Exp& y) const {
        for (int j : nf22[q22.index(y)]) BinaryBasis::flip(column, block[mask]*dim22+j);
    }

    void add_monomial(std::vector<uint64_t>& column, const Exp& x) const {
        const int mask = parity(x);
        if (mask == 31) BinaryBasis::flip(column, offset+q21.index(half(x)));
        else if (__builtin_popcount(mask) == 3) add_lower(column, mask, half(x));
    }

    Exp representative(int index) const {
        if (index >= offset) return lift(q21.monomials[index-offset], 31);
        return lift(q22.monomials[q22.survivors[index%dim22]], masks[index/dim22]);
    }

    Vector action(const Exp& x, int g) const {
        auto column = basis.column();
        action_terms(x, g, [&](const Exp& y) { add_monomial(column, y); });
        return basis.reduce(std::move(column));
    }
};

int fixed_rank_21(const Quotient& q) {
    const int dimension = q.survivors.size();
    BinaryBasis basis(3*dimension);
    int rank = 0;
    for (int i : q.survivors) {
        auto column = basis.column();
        for (int g = 0; g < 3; ++g) {
            for (int j : q.action(q.monomials[i], g)) {
                BinaryBasis::flip(column, g*dimension+j);
            }
        }
        rank += basis.insert(std::move(column));
    }
    return rank;
}

int main(int argc, char** argv) {
    bool weight_order = true, write_witness = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view option = argv[i];
        if (option == "--lex") weight_order = false;
        else if (option == "--witness") write_witness = true;
        else {
            std::cerr << "Usage: " << argv[0] << " [--lex] [--witness]\n";
            return 2;
        }
    }

    const Quotient q21(21, weight_order), q22(22, weight_order), q23(23, weight_order);
    const int m21 = q21.survivors.size(), m22 = q22.survivors.size(), m23 = q23.survivors.size();
    const int rank21 = fixed_rank_21(q21);
    const int one_odd_rank = one_odd_residual_rank(q23);
    std::cout << "Cohit dimensions in degrees 21, 22, 23: "
              << m21 << ' ' << m22 << ' ' << m23 << '\n';
    std::cout << "Degree 21 fixed-map rank: " << rank21 << '\n';
    std::cout << "Degree 47 one-odd residual rank: " << one_odd_rank << '/' << 5*m23 << '\n';
    if (one_odd_rank != 5*m23) {
        std::cerr << "The one-odd block failed its full-rank check.\n";
        return 1;
    }

    const auto nf21 = all_normal_forms(q21);
    const Degree47 q47(q21, q22);
    const auto basis47 = q47.basis.free_rows();
    const int rows = q47.offset+q21.monomials.size();
    const int m47 = basis47.size();
    BinaryBasis fixed(3*rows), combined(3*rows+m21);
    std::vector<Vector> histories(write_witness ? 3*rows : 0);
    Vector witness, scratch;
    int fixed_rank = 0, combined_rank = 0;
    for (int row : basis47) {
        const auto x = q47.representative(row);
        auto fixed_col = fixed.column();
        auto combined_col = combined.column();
        if (parity(x) == 31) {
            for (int j : nf21[q21.index(half(x))]) BinaryBasis::flip(combined_col, j);
        }
        for (int g = 0; g < 3; ++g) {
            for (int j : q47.action(x, g)) {
                BinaryBasis::flip(fixed_col, g*rows+j);
                BinaryBasis::flip(combined_col, m21+g*rows+j);
            }
        }
        Vector used_pivots;
        int new_pivot = -1;
        const bool independent = fixed.insert(std::move(fixed_col),
                                              write_witness ? &used_pivots : nullptr,
                                              &new_pivot);
        fixed_rank += independent;
        combined_rank += combined.insert(std::move(combined_col));
        if (write_witness) {
            Vector history{row};
            for (int i : used_pivots) xor_sorted(history, histories[i], scratch);
            if (independent) histories[new_pivot] = std::move(history);
            else witness = std::move(history);
        }
    }
    std::cout << "Degree 47 reduced ambient dimension: " << rows << '\n';
    std::cout << "Degree 47 reduced hit rank: " << rows-m47 << '\n';
    std::cout << "Degree 47 cohit dimension: " << m47 << '\n';
    std::cout << "Degree 47 fixed-map rank: " << fixed_rank << '\n';
    std::cout << "Degree 47 combined rank: " << combined_rank << '\n';
    std::cout << "Degree 47 fixed dimension: " << m47-fixed_rank << '\n';
    std::cout << "Degree 47 fixed Kameko kernel dimension: " << m47-combined_rank << '\n';
    if (m21 != 840 || m22 != 965 || m23 != 1245 || rank21 != 839
        || rows != 22300 || m47 != 1894 || fixed_rank != 1893 || combined_rank != 1894) {
        std::cerr << "The exact ranks differ from the claimed values.\n";
        return 1;
    }
    if (write_witness) {
        Vector image;
        std::array<Vector, 3> differences;
        for (int row : witness) {
            const auto x = q47.representative(row);
            if (parity(x) == 31) xor_sorted(image, nf21[q21.index(half(x))], scratch);
            for (int g = 0; g < 3; ++g) xor_sorted(differences[g], q47.action(x, g), scratch);
        }
        if (witness.empty() || image.empty()
            || std::any_of(differences.begin(), differences.end(),
                           [](const Vector& difference) { return !difference.empty(); })) {
            std::cerr << "The invariant representative failed its direct check.\n";
            return 1;
        }
        std::cout << "Degree 47 invariant exponent tuples (" << witness.size() << "):\n";
        for (int row : witness) {
            const auto x = q47.representative(row);
            std::cout << x[0] << ' ' << x[1] << ' ' << x[2] << ' ' << x[3] << ' ' << x[4] << '\n';
        }
    }
    std::cout << "PASS\n";
}
