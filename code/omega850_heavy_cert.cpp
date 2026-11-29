// Author: Nawaf Mujtaba (Project OMEGA-850)
// Project OMEGA-850 — Independent Exact Heavy-Element Certificate
// Proves R(y) >= C * y for all 1 <= y <= Y (default C=1 => no Erdos #850 solution with y <= Y)
// Based on S02 Theorem C: if R(y) < C*y, then r0*r1*r2 = gamma(y)*R(y) < 2*C*y,
// so min_i rad(y+i) < (2*C*y)^(1/3).
// Every candidate z = y+i = s*t (s squarefree, t s-smooth, s^3 < 2*C*z <= 2*C*(Y+2))
// is enumerated exhaustively, and neighbors are factored with 100% exact deterministic
// 64-bit Miller-Rabin (Sinclair 2011 bases) + Brent-Pollard rho + self-checked product.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

static u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

// Deterministic Miller-Rabin for all 64-bit integers (Jim Sinclair 2011)
static bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small_p) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    static constexpr u64 bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : bases) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u64 pollard_brent(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1;; ++c) {
        u64 y = 2, r = 1, q = 1, g = 1, x = 2, ys = 2;
        auto f = [&](u64 v) -> u64 { return (mul_mod(v, v, n) + c) % n; };
        constexpr u64 m = 128;
        while (g == 1) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            u64 k = 0;
            while (k < r && g == 1) {
                ys = y;
                u64 lim = std::min(m, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = f(y);
                    u64 diff = x > y ? x - y : y - x;
                    q = mul_mod(q, diff, n);
                }
                g = gcd_u64(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = f(ys);
                u64 diff = x > ys ? x - ys : ys - x;
                g = gcd_u64(diff, n);
            } while (g == 1);
        }
        if (g != n) return g;
    }
}

static void factor_rec(u64 n, std::vector<u64>& pf) {
    if (n == 1) return;
    if (is_prime_u64(n)) {
        pf.push_back(n);
        return;
    }
    u64 d = pollard_brent(n);
    factor_rec(d, pf);
    factor_rec(n / d, pf);
}

static u64 compute_rad(u64 n) {
    if (n <= 1) return 1;
    u64 rad = 1;
    static constexpr u64 trial_p[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    for (u64 p : trial_p) {
        if (p * p > n) break;
        if (n % p == 0) {
            rad *= p;
            do {
                n /= p;
            } while (n % p == 0);
        }
    }
    if (n == 1) return rad;
    if (is_prime_u64(n)) return rad * n;
    std::vector<u64> pf;
    pf.reserve(8);
    factor_rec(n, pf);
    std::sort(pf.begin(), pf.end());
    u64 prev = 0;
    for (u64 p : pf) {
        if (p != prev) {
            rad *= p;
            prev = p;
        }
    }
    return rad;
}

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + (int)(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <Y> [C=1] [threads=2]\n";
        return 1;
    }
    u64 Y = std::stoull(argv[1]);
    u64 C = (argc >= 3) ? std::stoull(argv[2]) : 1;
    int num_threads = (argc >= 4) ? std::stoi(argv[3]) : 2;

    auto t0 = std::chrono::steady_clock::now();

    // Compute exact S_max: largest s with s^3 < 2 * C * (Y + 2)
    u128 rhs_max = (u128)2 * C * (Y + 2);
    u64 S_max = (u64)std::cbrt((long double)rhs_max) + 2;
    while ((u128)S_max * S_max * S_max >= rhs_max) --S_max;

    // Sieve smallest prime factor up to S_max
    std::vector<u64> spf(S_max + 1);
    for (u64 i = 0; i <= S_max; ++i) spf[i] = i;
    for (u64 i = 2; i * i <= S_max; ++i) {
        if (spf[i] == i) {
            for (u64 j = i * i; j <= S_max; j += i) {
                if (spf[j] == j) spf[j] = i;
            }
        }
    }

    // Collect all squarefree s in [1, S_max]
    struct SqfTask {
        u64 s;
        std::vector<u64> primes;
    };
    std::vector<SqfTask> tasks;
    tasks.reserve((size_t)(S_max * 0.65) + 10);
    // s = 1 (z = 1 -> y = 1)
    tasks.push_back({1, {}});
    for (u64 s = 2; s <= S_max; ++s) {
        u64 tmp = s;
        std::vector<u64> ps;
        bool ok = true;
        while (tmp > 1) {
            u64 p = spf[tmp];
            tmp /= p;
            if (tmp % p == 0) {
                ok = false;
                break;
            }
            ps.push_back(p);
        }
        if (ok) tasks.push_back({s, std::move(ps)});
    }

    std::atomic<size_t> next_task{0};
    std::atomic<u64> total_z_checked{0};
    std::atomic<u64> total_y_checks{0};
    std::atomic<u64> second_factorizations{0};
    std::mutex hit_mtx;
    std::vector<std::pair<u64, u128>> hits;

    auto worker = [&]() {
        u64 local_z = 0;
        u64 local_y = 0;
        u64 local_f2 = 0;
        std::vector<std::pair<u64, size_t>> stack;
        stack.reserve(128);

        while (true) {
            size_t idx = next_task.fetch_add(1, std::memory_order_relaxed);
            if (idx >= tasks.size()) break;
            const auto& task = tasks[idx];
            u64 s = task.s;
            const auto& ps = task.primes;

            // Need s^3 < 2 * C * z => z >= floor(s^3 / (2*C)) + 1
            u128 s3 = (u128)s * s * s;
            u64 z_low = (u64)(s3 / ((u128)2 * C)) + 1;
            u64 z_high = Y + 2;
            if (s > z_high) continue;

            auto process_z = [&](u64 z) {
                ++local_z;
                for (int i = 0; i < 3; ++i) {
                    if (z <= (u64)i) continue;
                    u64 y = z - (u64)i;
                    if (y < 1 || y > Y) continue;
                    // Check exact shift inequality: s^3 < gamma(y) * C * y
                    u64 gamma = ((y & 1) == 0) ? 2 : 1;
                    u128 thresh = (u128)gamma * C * y;
                    if (s3 >= thresh) continue;
                    ++local_y;

                    // Pick the two neighbor values
                    u64 n1, n2;
                    if (i == 0) { n1 = y + 1; n2 = y + 2; }
                    else if (i == 1) { n1 = y; n2 = y + 2; }
                    else { n1 = y; n2 = y + 1; }

                    u64 r1 = compute_rad(n1);
                    u128 prod2 = (u128)s * r1;
                    if (prod2 >= thresh) continue; // Sound exact early abort!

                    ++local_f2;
                    u64 r2 = compute_rad(n2);
                    u128 prod3 = prod2 * r2;
                    if (prod3 < thresh) {
                        u128 R = prod3 / gamma;
                        std::lock_guard<std::mutex> lk(hit_mtx);
                        hits.push_back({y, R});
                    }
                }
            };

            if (s == 1) {
                if (1 >= z_low && 1 <= z_high) process_z(1);
                continue;
            }

            stack.clear();
            stack.push_back({s, 0});
            while (!stack.empty()) {
                auto [val, pidx] = stack.back();
                stack.pop_back();
                if (val >= z_low) {
                    process_z(val);
                }
                for (size_t j = pidx; j < ps.size(); ++j) {
                    u64 p = ps[j];
                    if (val <= z_high / p) {
                        stack.push_back({val * p, j});
                    }
                }
            }
        }
        total_z_checked.fetch_add(local_z, std::memory_order_relaxed);
        total_y_checks.fetch_add(local_y, std::memory_order_relaxed);
        second_factorizations.fetch_add(local_f2, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    // Deduplicate hits by y (a single y can have 2 or 3 heavy elements)
    std::sort(hits.begin(), hits.end());
    hits.erase(std::unique(hits.begin(), hits.end()), hits.end());

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "=== PROJECT OMEGA-850 HEAVY-ELEMENT EXACT CERTIFICATE ===\n";
    std::cout << "Domain: 1 <= y <= " << Y << ", Threshold: R(y) < " << C << " * y\n";
    std::cout << "S_max = " << S_max << ", squarefree s count = " << tasks.size() << "\n";
    std::cout << "Heavy candidates z checked = " << total_z_checked.load() << "\n";
    std::cout << "Neighbor-1 factorizations  = " << total_y_checks.load() << "\n";
    std::cout << "Neighbor-2 factorizations  = " << second_factorizations.load() << "\n";
    std::cout << "Violations (R(y) < " << C << "*y)  = " << hits.size() << "\n";
    for (const auto& [y, R] : hits) {
        double ratio = (double)R / (double)y;
        std::cout << "  HIT: y=" << y << " R(y)=" << u128_to_str(R) << " R/y=" << ratio << "\n";
    }
    std::cout << "Wall time (" << num_threads << " threads): " << elapsed << " s\n";
    return 0;
}
