// Author: Nawaf Mujtaba (Project OMEGA-850)
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

struct Candidate {
    std::uint64_t k;
    std::uint64_t p;
    std::uint64_t q;
    std::uint64_t modulus;
};

static bool is_prime(std::uint64_t p) {
    if (p < 2) return false;
    for (std::uint64_t d = 2; d <= p / d; ++d)
        if (p % d == 0) return false;
    return true;
}

static bool has_exact_two_prime_support(std::uint64_t n, std::uint64_t p,
                                        std::uint64_t q) {
    if (p == q || !is_prime(p) || !is_prime(q)) return false;
    while (n % p == 0) n /= p;
    while (n % q == 0) n /= q;
    return n == 1;
}

static std::vector<std::uint64_t> power_cycle(std::uint64_t base,
                                               std::uint64_t modulus) {
    std::set<std::uint64_t> seen;
    std::vector<std::uint64_t> residues;
    std::uint64_t value = 1;
    while (true) {
        value = (value * base) % modulus;
        if (seen.count(value) != 0) return residues;
        seen.insert(value);
        residues.push_back(value);
    }
}

int main() {
    const Candidate candidates[] = {
        {37, 3, 5, 27},
        {45, 7, 13, 1421},
        {61, 3, 41, 9},
        {76, 3, 17, 27},
        {77, 5, 31, 2525},
        {85, 3, 19, 189},
        {93, 11, 17, 8349},
    };

    std::uint64_t total = 0;
    for (const Candidate& c : candidates) {
        if (!has_exact_two_prime_support(2 * c.k + 1, c.p, c.q)) return 2;
        const auto ps = power_cycle(c.p, c.modulus);
        const auto qs = power_cycle(c.q, c.modulus);
        std::uint64_t hits = 0;
        for (std::uint64_t u : ps) {
            for (std::uint64_t v : qs) {
                const std::int64_t delta = static_cast<std::int64_t>(u) -
                                            static_cast<std::int64_t>(v);
                const std::int64_t sum_minus_two =
                    static_cast<std::int64_t>(u) + static_cast<std::int64_t>(v) - 2;
                const std::int64_t f = delta * delta -
                    static_cast<std::int64_t>(2 * c.k) * sum_minus_two;
                if (f % static_cast<std::int64_t>(c.modulus) == 0) ++hits;
            }
        }
        const std::uint64_t checked =
            static_cast<std::uint64_t>(ps.size()) * qs.size();
        total += checked;
        if (hits != 0) return 3;
        std::cout << "k=" << c.k << " p=" << c.p << " q=" << c.q
                  << " modulus=" << c.modulus
                  << " cycle_p=" << ps.size() << " cycle_q=" << qs.size()
                  << " checked=" << checked << " hits=" << hits << "\n";
    }
    std::cout << "candidates=7 total_pairs_checked=" << total
              << " all_obstructed=yes\n";
    return 0;
}
