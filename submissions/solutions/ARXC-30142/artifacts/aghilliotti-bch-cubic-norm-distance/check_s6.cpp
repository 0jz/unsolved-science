#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

// Certificate arithmetic for GF(2^18), f = X^18 + X^3 + 1.
constexpr uint32_t degree = 18;
constexpr uint32_t leading = 1 << degree;
constexpr uint32_t modulus = 0x40009;
constexpr uint32_t beta = 0x36df0;
constexpr uint32_t length = 4161;

uint32_t mul(uint32_t x, uint32_t y) {
    uint32_t z = 0;
    while (y) {
        if (y & 1) z ^= x;
        x <<= 1;
        if (x & leading) x ^= modulus;
        y >>= 1;
    }
    return z;
}

int main() {
    std::vector<uint64_t> syndromes;
    syndromes.reserve(length);
    uint32_t element = beta;
    for (uint32_t i = 1; i < length; ++i) {
        uint32_t cube = mul(element, mul(element, element));
        syndromes.push_back((uint64_t{element} << degree) | cube);
        element = mul(element, beta);
    }
    if (element != 1) return 2;

    // A normalized weight-five support consists of position zero and four
    // distinct nonzero positions. Its two pairs must have opposite syndromes
    // under this involution. Pair overlap could only add false positives,
    // so an empty intersection certifies absence of every weight-five word.
    const size_t count = syndromes.size();
    std::vector<uint64_t> pairs;
    pairs.reserve(count * (count - 1) / 2);
    for (size_t i = 0; i < count; ++i)
        for (size_t j = i + 1; j < count; ++j)
            pairs.push_back(syndromes[i] ^ syndromes[j]);
    std::sort(pairs.begin(), pairs.end());
    const uint64_t unit_syndrome = (uint64_t{1} << degree) | 1;
    size_t matches = 0;
    for (const uint64_t pair : pairs)
        matches += std::binary_search(pairs.begin(), pairs.end(), pair ^ unit_syndrome);
    std::cout << "{\"length\":" << length << ",\"pairs\":" << pairs.size()
              << ",\"complement_matches\":" << matches << "}\n";
    return matches ? 1 : 0;
}
