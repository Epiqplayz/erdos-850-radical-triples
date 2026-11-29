// Author: Nawaf Mujtaba (Project OMEGA-850)
// erdos850_cert2.cpp — unified heavy-element certificate for R(y) >= T*y.
// Proof of completeness: notes/erdos850_research_note.md, Theorems B & C.
//   R(y) < T*y  =>  some m in {y, y+1, y+2} satisfies  2T*q(m)^3 > m(m-1),
//   and every such m arises as m = s*t with s powerful, t squarefree, gcd(t, rad s)=1,
//   t < 2*sqrt(T)*q(s)^{3/2}/s.  Streaming enumeration; exact tests only.
//
// Build: g++ -O3 -std=c++17 -o certify2 erdos850_cert2.cpp
// Modes:
//   certify2 brute  <N>          exact check of every y in [1, N]   (SPF sieve, N <= 3e7)
//   certify2 cert   <N> <T>      certify R(y) >= T*y for all y in [1, N]; exact list of failures
//   certify2 crosscheck <K>      FNV-1a hash of exact R(y), y = 1..K  (K <= 3e6)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef __int128 i128;
typedef unsigned u32;

static u64 modmul(u64 a, u64 b, u64 m){ return (u64)((i128)a * b % (i128)m); }
static u64 modpow(u64 a, u64 e, u64 m){
    u64 r = 1 % m;
    while (e){ if (e & 1) r = modmul(r, a, m); a = modmul(a, a, m); e >>= 1; }
    return r;
}
static bool isPrime(u64 n){
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL})
        if (n % p == 0) return n == p;
    u64 d = n - 1; int r = 0;
    while ((d & 1) == 0){ d >>= 1; r++; }
    for (u64 a : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}){
        u64 x = modpow(a % n, d, n);
        if (x == 1 || x == n - 1) continue;
        bool bad = true;
        for (int j = 1; j < r; j++){ x = modmul(x, x, n); if (x == n - 1){ bad = false; break; } }
        if (bad) return false;
    }
    return true;
}
static u64 pollard(u64 n){
    if (n % 2 == 0) return 2;
    static mt19937_64 rng(0x243F6A8885A308D3ULL);
    for (;;){
        u64 c = rng() % (n - 1) + 1, x = rng() % (n - 2) + 2, y = x, d = 1;
        while (d == 1){
            x = (modmul(x, x, n) + c) % n;
            y = (modmul(y, y, n) + c) % n; y = (modmul(y, y, n) + c) % n;
            d = std::gcd(x > y ? x - y : y - x, n);
        }
        if (d != n) return d;
    }
}
static void factorRec(u64 n, vector<u64>& out){
    if (n == 1) return;
    if (isPrime(n)){ out.push_back(n); return; }
    u64 d = pollard(n);
    factorRec(d, out); factorRec(n / d, out);
}
static vector<pair<u64,int>> factorMap(u64 n){
    vector<u64> v; factorRec(n, v);
    sort(v.begin(), v.end());
    vector<pair<u64,int>> mp;
    for (size_t i = 0; i < v.size();){
        size_t j = i + 1; while (j < v.size() && v[j] == v[i]) j++;
        mp.emplace_back(v[i], (int)(j - i)); i = j;
    }
    return mp;
}

// ---------- global certificate state ----------
static u64 g_N, g_M, g_T;
static vector<u64> primes;
static u64 s_count, raw_cand, disc_cand, true_cand, l1_pass, checked_y, bad_y;
static long double g_minRatio = 1e300L; static u64 g_argmin = 0;
static std::set<u64> g_failList;   // unique failing y values

static inline i128 twoT(){ return (i128)2 * g_T; }
// largest lo with 2T*lo^3 <= m(m-1)   (i.e., lo = floor(cbrt(m(m-1)/(2T))))
static u64 floorLo(u64 m){
    i128 mm = (i128)m * (i128)(m - 1);
    long double rhs = (long double)mm / (long double)twoT();
    u64 lo = (u64)powl(rhs, 1.0L / 3.0L);
    while ((i128)2 * g_T * (i128)(lo + 1) * (lo + 1) * (lo + 1) <= mm) lo++;
    while ((i128)2 * g_T * lo * lo * lo > mm) lo--;
    return lo;
}
static u64 icbrt(u64 n){
    u64 x = (u64)powl((long double)n, 1.0L / 3.0L);
    while ((i128)(x + 1) * (x + 1) * (x + 1) <= (i128)n) x++;
    while (x > 0 && (i128)x * x * x > (i128)n) x--;
    return x;
}
static bool isSquarefree(u64 t){
    if (t == 1) return true;
    for (u64 p : primes){
        if (p > t / p) break;
        if (t % p == 0){ t /= p; if (t % p == 0) return false; }
    }
    return true;
}
struct CapAcc { u64 cap, acc = 1; CapAcc(u64 c) : cap(c) {}
    void mul(u64 p){ if (acc == cap) return; if (acc > cap / p) acc = cap; else acc *= p; }
    bool saturated() const { return acc == cap; } };
// exact test R(y) >= g_T * y via distinct-prime union (2 counted once); logR for stats
static bool checkY(u64 y, long double* logRout){
    auto a0 = factorMap(y), a1 = factorMap(y + 1), a2 = factorMap(y + 2);
    CapAcc cap(g_T * y);
    for (auto &pr : a0) cap.mul(pr.first);
    for (auto &pr : a1) cap.mul(pr.first);
    for (auto &pr : a2){ if (y % 2 == 0 && pr.first == 2) continue; cap.mul(pr.first); }
    if (logRout){
        long double L = 0;
        for (auto &pr : a0) L += logl((long double)pr.first);
        for (auto &pr : a1) L += logl((long double)pr.first);
        for (auto &pr : a2) if (!(y % 2 == 0 && pr.first == 2)) L += logl((long double)pr.first);
        *logRout = L;
    }
    return cap.saturated();
}
static void processCandidateM(u64 m, u64 qs){
    // invariant checks (a),(b) — exact, full fresh factorization of m
    {
        auto mp = factorMap(m);
        u64 qq = 1, F = 1, P2 = 1, Ge4 = 1;
        for (auto &pq : mp){
            u64 p = pq.first; int a = pq.second;
            if (a == 1) F *= p;                     // squarefree exponent-1 kernel
            else if (a == 2) P2 *= p;               // prod_{a=2} p
            else if (a >= 4){ for (int t = 0; t < a - 3; t++) Ge4 *= p; }
            if (a >= 2){ for (int t = 1; t < a; t++) qq *= p; }
        }
        i128 lhsA = (i128)2 * g_T * (i128)m * (i128)Ge4;
        i128 rhsA = (i128)F * F * (i128)(m - 1) * (i128)P2;
        if (qq != qs || !(lhsA > rhsA)){
            fprintf(stderr, "[cert] INVARIANT VIOLATION m=%llu qq=%llu qs=%llu lhs=%.0Lf rhs=%.0Lf (BUG)\n",
                    (unsigned long long)m, (unsigned long long)qq, (unsigned long long)qs,
                    (long double)lhsA, (long double)rhsA);
            _exit(2);
        }
        l1_pass++;
    }
    u64 ys[3] = { m, m >= 1 ? m - 1 : 0ULL, m >= 2 ? m - 2 : 0ULL };
    for (u64 y : ys){
        if (y == 0 || y > g_N) continue;
        long double logR;
        bool ok = checkY(y, &logR);
        checked_y++;
        long double ratio = expl(logR - logl((long double)y));
        if (ratio < g_minRatio){ g_minRatio = ratio; g_argmin = y; }
        if (!ok){ bad_y++; g_failList.insert(y); }
    }
}
static void processPowerful(u64 s, u64 qs, u64 rads){
    s_count++;
    // necessary condition (Thm. B): t < 2*sqrt(T)*qs^{3/2}/s ; keep +2 margin
    long double Bt = 2.0L * sqrtl((long double)g_T) * powl((long double)qs, 1.5L) / (long double)s;
    u64 tmax = (u64)min((long double)(g_M / s), Bt + 2.0L);
    for (u64 t = 1; t <= tmax; t++){
        if (std::gcd(t, rads) != 1) continue;
        if (!isSquarefree(t)) continue;
        u64 m = s * t;
        raw_cand++;
        u64 lo = floorLo(m);                 // exact keep iff qs >= lo + 1
        if (qs <= lo){ disc_cand++; continue; }
        true_cand++;
        processCandidateM(m, qs);
    }
}
// exceptional sweep: squarefree m with q(m) = 1 can satisfy 2T > m(m-1) only for m <= ~sqrt(2T).
// Check every m in this tiny range directly (regardless of structure) so no candidate is missed.
static void exceptionalSweep(){
    u64 maxM = 2;
    while ((i128)maxM * (i128)(maxM + 1) < (i128)2 * g_T) maxM++;
    if (maxM > g_M) maxM = g_M;
    for (u64 m = 2; m <= maxM; m++){
        auto mp = factorMap(m);
        u64 qq = 1; for (auto &pq : mp){ for (int t = 1; t < pq.second; t++) qq *= pq.first; }
        if (qq != 1) continue;                    // powerful-part candidates handled by genPowerful
        if ((i128)2 * g_T > (i128)m * (i128)(m - 1)){   // q(m)=1: condition is 2T > m(m-1)
            raw_cand++; true_cand++;
            processCandidateM(m, 1);
        }
    }
}
static void genPowerful(int startIdx, u64 limit, u64 curS, u64 curRad, u64 curQ){
    for (size_t j = (size_t)startIdx; j < primes.size(); j++){
        u64 p = primes[j];
        if (curS > limit / (p * p)) break;
        u64 pw = 1;
        for (int a = 1; a <= 62; a++){
            if (pw > limit / p) break;
            pw *= p;
            if (a < 2) continue;
            if (curS > limit / pw) break;
            u64 ns = curS * pw, nrad = curRad * p, nq = curQ;
            for (int t = 1; t < a; t++) nq *= p;
            processPowerful(ns, nq, nrad);
            genPowerful((int)j + 1, limit, ns, nrad, nq);
        }
    }
}
static void sievePrimes(u64 limit){
    vector<char> comp(limit + 1, 0);
    for (u64 i = 2; i <= limit; i++) if (!comp[i]){
        primes.push_back(i);
        if (i <= limit / i) for (u64 j = i * i; j <= limit; j += i) comp[j] = 1;
    }
}

static int bruteMode(u64 N){
    u64 size = N + 2;
    vector<u32> spf(size + 1, 0);
    for (u64 i = 2; i <= size; i++) if (spf[i] == 0){
        spf[i] = (u32)i;
        if (i <= size / i) for (u64 j = i * i; j <= size; j += i) if (spf[j] == 0) spf[j] = (u32)i;
    }
    auto qradSmall = [&](u64 n, u64& q, u64& rad){
        q = 1; rad = 1; u64 m = n;
        while (m > 1){ u64 p = spf[m]; int a = 0; while (m % p == 0){ m /= p; a++; }
            rad *= p; for (int t = 1; t < a; t++) q *= p; }
    };
    long double minRatio = 1e300L; u64 argmin = 0; u64 bad = 0;
    for (u64 y = 1; y <= N; y++){
        u64 q0,q1,q2,r0,r1,r2;
        qradSmall(y,q0,r0); qradSmall(y+1,q1,r1); qradSmall(y+2,q2,r2);
        u64 g = (y % 2 == 0) ? 2 : 1;
        i128 R = (i128)r0 * r1; R = (R / (i128)g) * r2;
        bool ok = (R >= (i128)y);
        long double logR = logl((long double)r0) + logl((long double)r1) + logl((long double)r2) - logl((long double)g);
        long double ratio = expl(logR - logl((long double)y));
        if (ratio < minRatio){ minRatio = ratio; argmin = y; }
        if (!ok){ bad++; printf("COUNTEREXAMPLE y=%llu\n", (unsigned long long)y); }
    }
    printf("BRUTE N=%llu bad=%llu minRatio(R/y)=%.6Lf at y=%llu\n",
           (unsigned long long)N, (unsigned long long)bad, minRatio, (unsigned long long)argmin);
    return bad ? 1 : 0;
}

static int certMode(u64 N, u64 T){
    g_N = N; g_T = T; g_M = N + 2;
    u64 sq = (u64)sqrtl((long double)g_M) + 2;
    sievePrimes(sq);
    fprintf(stderr, "[cert2] N=%llu T=%llu M=%llu pi(sqrt(M))=%zu\n",
            (unsigned long long)N, (unsigned long long)T, (unsigned long long)g_M, primes.size());
    s_count = raw_cand = disc_cand = true_cand = l1_pass = checked_y = bad_y = 0;
    g_failList.clear();
    g_minRatio = 1e300L; g_argmin = 0;
    auto t0 = chrono::steady_clock::now();
    genPowerful(0, g_M, 1, 1, 1);
    exceptionalSweep();
    auto t1 = chrono::steady_clock::now();
    printf("CERT-T N=%llu T=%llu\n", (unsigned long long)N, (unsigned long long)T);
    printf("powerful_s=%llu\n", (unsigned long long)s_count);
    printf("raw_candidates=%llu discarded_exact=%llu true_candidates=%llu l1_assertions_passed=%llu\n",
           (unsigned long long)raw_cand, (unsigned long long)disc_cand, (unsigned long long)true_cand, (unsigned long long)l1_pass);
    printf("y_exactly_checked=%llu failing=%llu\n", (unsigned long long)checked_y, (unsigned long long)bad_y);
    if (!g_failList.empty()){
        printf("failing_y_list:"); for (u64 y : g_failList) printf(" %llu", (unsigned long long)y); printf("\n");
    }
    if (checked_y) printf("min_R_over_y_among_flagged=%.6Lf at y=%llu\n", g_minRatio, (unsigned long long)g_argmin);
    printf("wall_seconds=%.2f\n", chrono::duration<double>(t1 - t0).count());
    return bad_y ? 1 : 0;
}

static int crosscheckMode(u64 K){
    u64 h = 1469598103934665603ULL;
    for (u64 y = 1; y <= K; y++){
        auto a0 = factorMap(y), a1 = factorMap(y + 1), a2 = factorMap(y + 2);
        u64 r0 = 1, r1 = 1, r2 = 1;
        for (auto &pr : a0) r0 *= pr.first;
        for (auto &pr : a1) r1 *= pr.first;
        for (auto &pr : a2) r2 *= pr.first;
        i128 R = (i128)r0 * r1 * r2; if (y % 2 == 0) R /= 2;
        u64 Rv = (u64)(R % (i128)18446744073709551557ULL);
        for (int b = 0; b < 8; b++){ h ^= (Rv >> (8 * b)) & 0xFF; h *= 1099511628211ULL; }
    }
    printf("CROSSCHECK K=%llu FNV1a=0x%016llx\n", (unsigned long long)K, (unsigned long long)h);
    return 0;
}

int main(int argc, char** argv){
    if (argc < 3){ fprintf(stderr, "usage: %s brute <N> | cert <N> <T> | crosscheck <K>\n", argv[0]); return 2; }
    string mode = argv[1];
    u64 N = std::strtoull(argv[2], nullptr, 10);
    if (mode == "brute") return bruteMode(N);
    if (mode == "cert"){ u64 T = argc >= 4 ? std::strtoull(argv[3], nullptr, 10) : 1; return certMode(N, T); }
    if (mode == "crosscheck") return crosscheckMode(N);
    fprintf(stderr, "unknown mode\n"); return 2;
}
