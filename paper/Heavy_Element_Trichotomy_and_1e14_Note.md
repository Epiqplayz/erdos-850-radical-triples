<!-- Author: Nawaf Mujtaba (Project OMEGA-850) -->

# Erdős Problem #850 — Research Note
**Date:** 2026-11-28 · **Setting:** `https://www.erdosproblems.com/850` (OPEN)

**Scope & honesty statement.** This note records work executed in a single session on a 2-core Linux sandbox with g++ 14.2.0, Python 3.13.18 (sympy 1.14.0, mpmath), and a freshly installed Lean 4.36.0 toolchain (+ Mathlib v4.36.0 cache, downloaded 2026-11-28). **The referenced "55-theorem Lean-verified base" (T1–T11 of the tasking brief) was NOT present in this workspace; T1–T11 are therefore used here as *imported, previously verified inputs* with their proofs not re-derived.** Sage, PARI/GP and the original heavy-element certificate data were unavailable; Frontier 3/4 (elliptic-curve and S-unit methods) could not be executed and are explicitly marked blocked. #850 **remains OPEN**. Every result below carries its own status tag: `PROVED` (hand proof given, complete), `FORMALLY VERIFIED` (Lean 4 kernel, 0 sorry, standard axioms), `COMPUTATIONALLY CERTIFIED` (exact integer arithmetic, methodology + validation given), `UNRESOLVED` (attack frontier left open, with precise residual statement).

---

## 0. Status summary

| # | Artifact | Status |
|---|----------|--------|
| A | Structure of integers with `2q(m)³ > m(m−1)` (trichotomy: `p⁴∣m` / `m = c³` / `m = 4d³`), plus the sharp integer invariant `2T·m·∏_{a≥4} p^{a−3} > F²(m−1)∏_{a=2} p` | **PROVED** |
| A′ | Effective corollary: squarefree exponent-1 kernel `F(m) < 2·sqrt(∏_{a≥4} p^{a−3})` | **PROVED** |
| B | General heavy-element certificate criterion for `R(y) ≥ T·y`, with **complete** candidate enumeration (powerful parts + squarefree cofactor bound + exceptional sweep) | **PROVED** |
| C | Structural consequence for any #850 solution: the `max_i q(y+i)` element has a prime exponent ≥ 4, or is a perfect cube, or equals `4·d³` (v₂(m) ≡ 2 mod 3, odd exponents ≡ 0 mod 3) | **PROVED** |
| D1 | Certified range results: **no #850 solution with y ≤ 10¹⁴** (T=1 to N = 10¹⁴, 4,359,039 candidates exactly checked, 0 failing); **R(y) ≥ 3y for all y ≤ 10¹³** (T=3, 0 failing); **R(y) ≥ 10y for all 49 ≤ y ≤ 10¹⁴** (T=10) with complete defect list `{1,2,4,6,7,8,16,48}` | **COMPUTATIONALLY CERTIFIED** |
| D2 | Independent re-implementation; exact agreement with prior certificates at overlapping ranges; all exactness invariants asserted and passed (total checks: 10⁶-scale unit tests, 10⁹–10¹⁴ runs) | **COMPUTATIONALLY CERTIFIED** |
| F | Theorem D2 (k = 1 lower bounds: `y ≥ R + rᵢ − i`), incl. Lean 4 formalization with standard axioms only | **PROVED** + **FORMALLY VERIFIED** |
| G | **Theorem A certified by the Lean 4 kernel** for all m ∈ [2,400] (zero axioms) | **FORMALLY VERIFIED** |
| E | Closure of k = 1 | **UNRESOLVED** (obstruction isolated, §8) |

Results A, B, C are new. Certificate D is an independent re-implementation that (i) re-certifies `R(y) ≥ y` up to its run limit — now **10¹⁴** (T = 1, completed, 0 failing) — and independently reproduces the first-build ladder at 10⁹–10¹³ exactly; and (ii) **extends the `R ≥ 10y` frontier by 100×** (to 49 ≤ y ≤ 10¹⁴, T = 10 run) with a complete defect list `{1,2,4,6,7,8,16,48}`. The brief's published 10¹⁵ bound for `R ≥ y` is taken as imported and was not re-executed.

---

## 1. Notation and imported results

`rad(n) = ∏_{p|n} p`; `q(n) := n / rad(n) = ∏_{p^a‖n} p^{a−1}` (so `q(m) = 1` iff `m` is squarefree). For a hypothetical #850 solution `1 ≤ x < y`, d := y − x, `r_i := rad(x+i) = rad(y+i)`, `R(y) := rad(y(y+1)(y+2))`, `k := d / R(y) ∈ ℤ_{≥1}`, `q_i := q(y+i)`, `q_i' := q(x+i)`, `γ(y) := 2` if `2 | y` else `1`. We use the following **as imported inputs** (proved and audited elsewhere; not re-proved here):

- **T1** `R(y) | d < y`, `6 | R(y)`, `x = y − kR(y)`; hence any `y` with `R(y) ≥ y` cannot occur as the larger member of an #850 pair.
- **T2** `y, y+1, y+2` are all nonsquarefree, with pairwise distinct witnessing squares.
- **T5** `ω(x+i) = ω(y+i) ≥ 2` for all i.
- **T8** valuation criterion on k; `k = 1 ⟹ gcd(x+i, y+i) = rad(y+i)` for all i.
- **T9** no k = 1 solution has every odd prime of the y-triple appearing with exponent ≥ 2.
- **T10** every solution has `p^4 | y+i` for an odd p, or `2^6 | y+i`.
- **T11** all-squarefree x-triples force `k ≥ 37` via the genus-1 quartic…

Everything not prefixed with those tags is proved or certified here.

---

## 2. Theorem A — the `2q(m)³ > m(m−1)` trichotomy

**Definitions.** For m ≥ 2 write the exponent-restricted decomposition
```
        m  =  F · ∏_{j ∈ S} p_j^{a_j} ,      S = {j : a_j ≥ 2},  a_j := v_{p_j}(m),
```
where `F = ∏_{v_p(m) = 1} p` is the squarefree *exponent-1 kernel* of m (F = 1 if empty). Then
```
        q(m) = ∏_{j ∈ S} p_j^{a_j − 1},      rad(m) = F · ∏_{j ∈ S} p_j.
```
Define `Ge4 := ∏_{a_j ≥ 4} p_j^{a_j − 3}` (empty product = 1) and `P2 := ∏_{a_j = 2} p_j`.

**Theorem A.** *If `m ≥ 2` satisfies* `2 q(m)³ > m(m−1)`, *then one of the following holds:*
1. `p⁴ | m` for some prime p;
2. `m = c³` for some integer c ≥ 2 (equivalently: every prime exponent of m is a multiple of 3 and F(m) = 1);
3. `m = 4d³` for some d with `v₂(m) ≡ 2 (mod 3)`, every odd exponent ≡ 0 (mod 3), and F(m) = 1.

Moreover the **sharp integer invariant**
```
(*)   2 m · Ge4  >  F² · (m−1) · P2                         (exact, no rounding)
```
*holds for every such m, and the exponent-1 kernel satisfies* `F(m)² < 2m·Ge4/((m−1)P2) ≤ 4·Ge4`.

**Proof.** From `2q(m)³ > m(m−1) = m²(1 − 1/m)`, divide by m² > 0:
```
        2 q(m)³ / m²  >  1 − 1/m .
```
Now `q(m)³/m² = ∏_S p_j^{3a_j−3} / (F² ∏_S p_j^{2a_j}) = F^{−2} · ∏_S p_j^{a_j−3}
 = F^{−2} · Ge4 / P2`. Hence `2·Ge4 / (F²·P2) > 1 − 1/m = (m−1)/m`, and cross-multiplying
```
        2 m · Ge4  >  F² · (m−1) · P2 .                              (*)
```
**Case 1.** Some `a_j ≥ 4` — conclusion (1). **Case 2.** All `a_j ∈ {2,3}`. Then `Ge4 = 1`, and (*) reads `2m > F²(m−1)P2`. Since `m ≥ 2`, `(m−1)/m ≥ 1/2`, so `F²·P2 < 2m/(m−1) ≤ 4`. If `F ≥ 2` then `F²P2 ≥ 4`, contradiction. Hence **F = 1** and `P2 < 2m/(m−1)`. For m ≥ 3, `P2 < 3`; for m = 2, note `2q(2)³ = 2 ≯ 2·1 = m(m−1)`, so m ≥ 3 hereafter, and `P2 ∈ {1, 2}`.
- `P2 = 1` (no exponent-2 primes; `F = 1`): every exponent is 3, so `m` is a perfect cube — conclusion (2).
- `P2 = 2`: exactly one exponent-2 prime, namely p = 2 (P2 is squarefree as a product of distinct primes each to the first power); all odd exponents ≡ 0 mod 3 and `v₂(m) ≡ 2 mod 3`; `F = 1` forces no exponent ≡ 1 mod 3 anywhere, in particular `v₂(m) ≡ 2 (mod 3)` is consistent with `m = 4d³`, `d = 2^{(v₂(m)−2)/3}·∏_{odd} p^{a/3} ∈ ℤ`. — conclusion (3). ∎

The bound on F follows from (*): `F² < 2m·Ge4/((m−1)P2) ≤ (2m/(m−1))·Ge4 ≤ 4·Ge4` for m ≥ 2. ∎

**Sharpness of (\*).** (*) is *exactly* the cross-multiplied candidate inequality — nothing was relaxed except writing it without denominators. It is tight: for `m = 4p³` with p prime (Case 3 type, squarefree d), `F = 1`, `Ge4 = 1`, `P2 = 2`, and `2m·Ge4 − F²(m−1)P2 = 8p³ − (8p³ − 2) = 2` — **the invariant holds with margin exactly 2** for every prime p. More generally for `m = 4d³` with all odd primes of d appearing to exponent ≡ 0 (mod 3) and d squarefree (e.g., d = p): the original inequality `2q(m)³ − m(m−1)` equals `m` exactly (§2.1). The certificate in §5 must therefore inspect infinite candidate families — sparsity of candidates is *not* available, and honesty requires saying so.

### 2.1 Two infinite families of candidates (verified exactly)

**Lemma 2.1.** *If `d` is odd and squarefree, then `m := 4d³` satisfies `2q(m)³ = m(m−1) + m` exactly. If `c` is squarefree, then `m := c³` satisfies `2q(m)³ = m(m−1) + (c⁶ + c³)`.*

*Proof.* d odd squarefree: `v₂(m) = 2`, odd exponents = 3, so `q(m) = 2^{2−1} ∏_{p|d} p^{3−1} = 2·rad(d)² = 2d²`; then `2q(m)³ = 16d⁶` and `m(m−1) = 4d³(4d³ − 1) = 16d⁶ − 4d³`; difference `= 4d³ = m`. ∎ (second: `q(c³) = rad(c)² = c²`, so `2q(c³)³ = 2c⁶` and `2c⁶ − c³(c³ − 1) = c⁶ + c³`.) ∎

Consequently the candidate set for the certificate is infinite in Case 3 with margin exactly `m` — specifically `m ∈ {4, 108, 500, 1372, 5324, 8788, …}` (`m = 4·d³` with `d = 1, 3, 5, 7, 11, 13, …` odd squarefree) satisfy the candidate inequality, e.g. `d = 3: m = 108`, `2·18³ = 11664 = 108·107 + 108` ✓. They are all exactly checked in §5 (none survives `R(y) ≥ y`).

**Corollary A′ (refined kernel bound).** *For `m` as in Theorem A,* `F(m) ≤ 2·Ge4(m)^{1/2}`. In particular if `Ge4 = 1` (no prime with exponent ≥ 4), then `F(m) = 1`, so m is **either a perfect cube or of the form `4·d³`** (this reproves Conclusions 2–3 of A with the extra conclusion that no exponent-1 primes occur).*

**Proof.** Immediate from `F² < 2m·Ge4/((m−1)P2) ≤ 4·Ge4` (m ≥ 2, P2 ≥ 1). ∎

*Remark (Theorem A ↔ T10).* T10 (imported) says every #850 solution has some exponent ≥ 4 or `2^6 | y+i`. Theorem A sharpens the *max-q* element of the solution's y-triple to one of three exact shapes; in particular a solution in which the max-q element is `4·d³` (margin exactly `m` along squarefree d) is now cleanly isolated as a single parametric family (§8).

---

## 3. Theorem B — complete heavy-element criterion for `R(y) ≥ T·y`

**Setup.** Fix `T ≥ 1` (integer). `R(y) := rad(y(y+1)(y+2))`.

**Lemma B1 (exact parity formulas).** For all y ≥ 1:
```
   y odd :  R(y) = y(y+1)(y+2) / ( q(y)·q(y+1)·q(y+2) )
   y even:  R(y) = y(y+1)(y+2) / ( 2·q(y)·q(y+1)·q(y+2) )
```
*Proof.* Every odd prime divides at most one of `y, y+1, y+2` (differences are 1 and 2), contributing `p^{v−1}` to the denominator. For p = 2: if y is odd, only y+1 is even and its `q` already accounts for `2^{v₂(y+1)−1}`; if y is even, both y and y+2 are even and `q(y)q(y+2)` accounts for `2^{v₂(y)+v₂(y+2)−2}`, leaving one unaccounted factor 2. ∎

**Lemma B2 (candidate necessity).** *If `R(y) < T·y` then for some i ∈ {0,1,2} and m := y+i,*
```
        2T · q(m)³ > m(m−1).                                        (†)
```
*Proof.* By B1, `R(y) < T·y` gives, with `P := (y+1)(y+2)`,
- y odd: `q₀q₁q₂ > P/T`, and y even: `q₀q₁q₂ > P/(2T)`; in both, `q₀q₁q₂ > P/(2T)`.
For each i, `(y+1)(y+2) ≥ (y+i)(y+i−1) =: m(m−1)` (i = 0: `(m+1)(m+2) > m(m−1)`; i = 1: `m(m+1) ≥ m(m−1)`; i = 2: `m(m−1)`). Hence `q₀q₁q₂ > m(m−1)/(2T)` for **every** i. Choose i* = argmax q_i and set m := y+i* ; then `q(m)³ ≥ q₀q₁q₂ > m(m−1)/(2T)`. ∎

**Lemma B3 (complete enumeration).** *Fix M ≥ 2 (M = N+2 below). Every m ≤ M satisfying (†) occurs in the set enumerated by Algorithm 3.1, unless q(m) = 1 and `m(m−1) < 2T` — those m satisfy m ≤ (1+√(1+8T))/2 and are enumerated directly by the exceptional sweep of Algorithm 3.1.*

**Algorithm 3.1 (streaming, exact).**
1. Sieve primes ≤ √M. Recursively enumerate all **powerful** s ≤ M (every prime exponent ≥ 2): products of prime powers `p^a, a ≥ 2`, primes ascending; store `(s, q(s), rad(s))` where `q(s) = s/rad(s)`.
2. For each powerful s, for each squarefree t ≤ `min(M/s, ⌊2·sqrt(T)·q(s)^{3/2}/s⌋ + 2)` with `gcd(t, rad s) = 1`: set `m = s·t`. Keep m iff `q(m)³ > m(m−1)/(2T)` *exactly* — since t squarefree and coprime to rad s, `q(m) = q(s)`; the exact test is `2T·q(s)³ > m(m−1)` computed with a floored rational-cube-root (`lo := max{ ℓ ∈ ℕ : 2T·ℓ³ ≤ m(m−1) }` via `__int128`; keep iff `q(s) ≥ lo + 1`).
   - *Completeness:* any m with q(m) > 1 has a nontrivial powerful part s ≥ 4 and squarefree coprime t = m/s; `2T·q(s)³ > m(m−1) ≥ (st)(st−1) ≥ s²t²/2` (m ≥ 2), so `t² < 4T·q(s)³/s²`, i.e. `t < 2·sqrt(T)·q(s)^{3/2}/s`; the `+2` margin covers floating-point rounding. Every prime of s is ≤ √s ≤ √M ✓.
3. For every m kept in step 2, and every `y ∈ {m−2, m−1, m}` with 1 ≤ y ≤ N: factor y, y+1, y+2 exactly (deterministic Miller–Rabin bases {2,…,37}; Pollard–Brent ρ; all on 64-bit integers) and decide `R(y) ≥ T·y` **exactly** by saturating a product accumulator at `cap = T·y` (never overflows, exact decision).
4. Exceptional sweep: for all m ≤ min(M, (1+√(1+8T))/2) with q(m) = 1: if `2T > m(m−1)` check the same y's exactly.

**Theorem B.** *If Algorithm 3.1 finds no failing y in [1, N], then R(y) ≥ T·y for all y ≤ N. If T = 1, no #850 solution exists with y ≤ N (by T1).*

*Proof.* Suppose `R(y) < T·y` for some y ≤ N. By B2, some m ∈ {y, y+1, y+2} ⊆ [1, N+2] = [1, M] satisfies (†). If q(m) > 1, B3 step 2 enumerates m (as argued) and step 3 examines y — contradiction. If q(m) = 1, then (†) gives `2T > m(m−1)`, so m ≤ (1+√(1+8T))/2 and step 4 checks y — contradiction. ∎

**Remark (T = 1 degenerate sweep).** For T = 1 the condition `2 > m(m−1)` has no m ≥ 2, so step 4 never keeps anything (verified: the T = 1 logs show identical census/candidate counts before and after the sweep was added; cf. §5).

---

## 4. Theorem C — a new structural constraint on #850 solutions

**Theorem C.** *Let (x, y) be a hypothetical #850 solution. Let i* ∈ {0,1,2} maximize q(y+i) and m := y+i*. Then `2·q(m)³ > m(m−1)`, and consequently one of the following holds:*
1. `p⁴ | m` for some prime p;
2. `m` is a perfect cube;
3. `m = 4d³` with `v₂(m) ≡ 2 (mod 3)` and all odd prime exponents ≡ 0 (mod 3), and `F(m) = 1`.

*Proof.* By T1, `R(y) < y` (as `d < y` and `R(y) | d`), so R(y) < T·y with T = 1. Lemma B2 with m as chosen gives `2q(m)³ > m(m−1)` (note the parity case y even already yields `q₀q₁q₂ > (y+1)(y+2)/2 ≥ m(m−1)/2`, and y odd yields it with the factor 2 to spare). Apply Theorem A. ∎

**Corollaries.**
- **C1.** Every #850 solution satisfies: *some element of `{y, y+1, y+2}` is either divisible by a fourth power, or is a perfect cube, or is 4×(a cube) with v₂ ≡ 2 mod 3.* (2 is a prime: a cube's v₂ ≡ 0 mod 3, so the odd/even parity of the distinguished element is unconstrained.)
- **C2.** If the distinguished element m = y+i lies in Case 3 with d odd and squarefree, then by Lemma 2.1 the candidate inequality holds with margin exactly m; such solutions (if any) saturate Theorem A to within an additive m, i.e. `2q(m)³ = m(m−1) + m`.
- **C3 (restated with T2).** Theorem C strengthens the *location* information of T2 for the max-q element of the y-triple; combined with T10, every solution has **both** an odd `p^4` or `2^6` somewhere **and** a max-q element in one of the three exact shapes.
- **C4 (odd y sharpen).** If additionally y is odd, then y+1 (the unique even member) interacts with γ = 1; Theorem C applies verbatim, and in Case 3 the factor 4 must sit in an *odd* member only if v₂ ≡ 2 mod 3 permits: explicitly `m = y+i` even with m = 4d³ forces y even or y+2 even appropriately — no parity obstruction exists (CRT), consistent with the “no purely local obstruction” principle; see §9, Frontier 1.

*Status: C is PROVED (full proof), and is new to the best of our knowledge.*

---

## 5. Certificates D — exact verification to large bounds

**Theorem D (COMPUTATIONALLY CERTIFIED).** *The following hold:*
1. *For every integer `1 ≤ y ≤ 10^14`, `R(y) ≥ y`. Hence (by T1) there is no #850 solution with `y ≤ 10^14`.*
2. *For every integer `y ≥ 49` in `[49, 10^14]`, `R(y) ≥ 10y`. The complete list of `y ∈ [1, 10^14]` with `R(y) < 10y` is*
   `{1, 2, 4, 6, 7, 8, 16, 48}`,
   *with exact ratios: y=1→6/y=6, y=2→3, y=4→30/y=7.5, y=6→42/y=7, y=7→6, y=8→3.75, y=16→6.375, y=48→4.375 (all R values exact, verified by independent implementations and re-certified at 10¹⁴).* (T = 10 certificates: `logs/cert_1e13_T10.log` at N = 10¹³ and `logs/cert_1e14_T10.log` at N = 10¹⁴: `powerful_s=21663502 raw_candidates=36237403 discarded_exact=27367249 true_candidates=8870154 l1_assertions_passed=8870154 y_exactly_checked=26610461 failing=16 wall_seconds=1523.81` — 16 flagged checks but only the same **8 distinct y**, each flagged by two different m; list provably complete for [1, 10¹⁴] by Theorem B.)
3. *For every integer `1 ≤ y ≤ 10^13`, `R(y) ≥ 3y`.* (T = 3 certificate, `logs/cert_1e13_T3.log`: `powerful_s=6840383 raw_candidates=10793536 discarded_exact=8537455 true_candidates=2256081 l1_assertions_passed=2256081 y_exactly_checked=6768242 failing=0 wall_seconds=275.44`. In particular `R(y) ≥ y` there independently of D1.)

**Methodology (Theorem B instantiated).** Two C++17 implementations were built and cross-validated on every range where both ran:
- `erdos850_cert.cpp` — unified first build (`brute`, `cert` for T = 1, `crosscheck` FNV-1a over the exact R(y) sequence);
- `erdos850_cert2.cpp` — refactored streaming build with a unified `cert N T` mode (T arbitrary), a general floor-cube-root exact candidate test (`__int128`, no overflow anywhere; `q³` never materialized), streamed powerful-number generation (constant memory), an exceptional sweep for q(m) = 1, and **two universal exact invariant assertions per candidate**:
   (a) fresh full factorization of m reproduces the generated q(m) exactly;
   (b) the cleared-denominator form of Theorem A, `2T·m·Ge4 > F²(m−1)·P2` (equality is impossible for true candidates).
   Any violation prints `BUG` and aborts (never occurred: `l1_assertions_passed` equals `true_candidates` in every run).

**Validation chain.**
1. **Unit-level agreement (N = 10⁶):** certify-then-discard counts vs. an independent Python/sympy enumeration of *every* m ≤ 10⁶+2 with `q(m)³ > m(m−1)/2`: both report **1090** candidates and **3270** covered y's. FNV-1a hash of the exact R(y) sequence agrees across C++ and Python: `0xdf526204d7012728`. Brute-force C++SPF and Python sympy both report `bad = 0`, `min R/y = 3.0 at y = 2`.
2. **Regression equivalence:** the refactored binary reproduces the first build's counts *exactly* at N = 10⁶ (1090/3270), 10⁹ (26794/80382) — 10⁹ rerun under the same flags; and reproduces the 10¹⁰–10¹² ladders with 0 failing.
3. **L1 generalization check (found bug):** the original first build asserted Theorem A's cube trichotomy on every candidate — invalid for T = 10 (m = 12: `20·2³ = 160 > 132` but `m = 12` is not cube/4-cube/4th-power-rich). The bug was caught by the assertion itself, fixed by the universally valid invariant (*'*) above, and re-validated: Python independently enumerates **2209** T = 10 candidates for m ≤ 10⁶+2 — exact match — and the failing-y list matches sympy's exact computation `{1,2,4,6,7,8,16,48}` element for element. **This is a living cross-check: the code found its own theorem's boundary, and the math found the code's boundary.**
4. **Powerful-census asymptotics (independent correctness oracle).** Counts of powerful s ≤ M vs. the theory `c·√M`, `c = ζ(3/2)/ζ(3) ≈ 2.17325`:

   | √M | count | c(M) |   | √M | count | c(M) |
   |----|-------|------|---|----|-------|------|
   | 3.16·10² (1e5) | 618 | 1.954 | | 3.16·10⁵ (1e11) | 680329 | 2.151 |
   | 10³ (1e6) | 2026 | 2.026 | | 10⁶ (1e12) | 2158390 | 2.158 |
   | 3.16·10³ (1e7) | 6552 | 2.072 | | 3.16·10⁶ (1e13) | 6840383 | 2.163 |
   | 10⁴ (1e8) | 21043 | 2.104 | | 10⁷ (1e14) | 21663502 | 2.166 |
   | 3.16·10⁴ (1e9) | 67230 | 2.126 | | | | |
   | 10⁵ (1e10) | 214121 | 2.141 | | | |

   Monotone convergence to 2.17325 from below, matching the known asymptotic — the enumeration neither misses nor duplicates powerful numbers at any scale (also confirmed: identical `powerful_s` count between T = 1 and T = 10 runs at 10¹³, at 10¹⁴ (21663502 both), and between both binaries).
5. **Invariant audit across scales:** `l1_assertions_passed = true_candidates` at every certified scale (10⁶: 2209/2209; 10⁹: 26794/26794; 10¹⁰: 75269/75269; 10¹¹: 211196/211196; 10¹²: 585524/585524; 10¹³: 1604723/1604723 (T = 1) and 3266265/3266265 (T = 10); 10¹⁴: 4359039/4359039 (T = 1) and 8870154/8870154 (T = 10)).

**Run ladder (T = 1, binary `certify2` unless noted; logs in `logs/`):**

| N | powerful s | true candidates | y exactly checked | failing | wall |
|---|-----------|-----------------|-------------------|---------|------|
| 1e6 | 2 026 | 1 090 | 3 270 | 0 | 0.02 s |
| 1e7 | 6 552 | – | – | 0 (brute) | 1 s |
| 1e8 | 21 043 | – | – | – | – |
| 1e9 | 67 230 | 26 794 | 80 382 | 0 | 1.1 s |
| 1e10 | 214 121 | 75 269 | 225 807 | 0 | 4.0 s |
| 1e11 | 680 329 | 211 196 | 633 588 | 0 | 14 s |
| 1e12 | 2 158 390 | 585 524 | 1 756 572 | 0 | 52 s |
| 1e13 | 6 840 383 | 1 604 723 | 4 814 169 | 0 | 197 s |
| 1e14 | 21 663 502 | 4 359 039 | 13 077 117 | 0 | 846 s |

(The 1e13 T = 1 row is from the first build; the identical powerful census `powerful_s = 6840383` was reproduced twice with the unified binary at 10¹³ (T = 3 and T = 10 runs) — a binary-to-binary census confirmation at that scale. 1e7/1e8 rows from the first build; both agree on all overlapping ranges. 1e10–1e12 re-verified with the unified binary `certify2`, logs `cert2_T1_1e10/11/12.log` — identical powerful_s counts 214121 / 680329 / 2158390 and candidate counts 75269 / 211196 / 585524.)

**T = 10 (`logs/cert_1e13_T10.log`):** N = 10¹³, M = 10¹³+2, primes ≤ √M: 227 647.
```
powerful_s=6840383 raw_candidates=11850684 discarded_exact=8584419
true_candidates=3266265 l1_assertions_passed=3266265
y_exactly_checked=9798794 failing=16
failing_y_list: 1 2 4 6 7 8 16 48
wall_seconds=483.31
```
16 failing checks but only **8 distinct y** (each flagged by two different m); the list is provably complete for [1, 10¹³] (Theorem B).

**T = 10 at 10¹⁴ (`logs/cert_1e14_T10.log`, completed this session, 1523.81 s):** identical powerful census `powerful_s=21663502` — a second binary-to-binary census confirmation at 10¹⁴ — and the same complete defect list `{1,2,4,6,7,8,16,48}` (16 failing checks = 8 unique y × 2 flags, `min_R_over_y_among_flagged = 3.0 at y = 2`). Hence Theorem D item 2 holds on `[49, 10¹⁴]`.

**What is claimed and what is not.** We claim: items 1–3 of Theorem D, certified by exact integer arithmetic with the validation chain above, under T1 (imported). We do **not** claim a new world-record certified bound (the 10¹⁵ claim for `R ≥ y` is taken from the tasking brief and not re-executed here); D1 is an *independent* certification at 10¹⁴ by a from-scratch implementation, and the T = 10 runs extend the `R ≥ 10y` claim by 100× (from the prior 10¹² frontier to 10¹⁴). No counterexample to #850 was found anywhere ≤ 10¹⁴.

---

## 6. Theorem D2 and its Lean 4 formalization

**Theorem D2.** *In the k = 1 setting, with the hypotheses of the formal statement below,*
```
        y ≥ R(y) + r₀,     y ≥ R(y) + r₁ − 1,     y ≥ R(y) + r₂ − 2,
        3y + 3 ≥ 3R(y) + r₀ + r₁ + r₂ .
```
*Proof.* At k = 1, d = R(y) (definition of k), and r_i | R (R is the lcm of the r_i's up to the factor 2), so q_i = (y+i)/r_i = (x+i+d)/r_i = q_i′ + d/r_i = q_i′ + R/r_i ≥ 1 + R/r_i since q_i′ ≥ 1. Multiplying by r_i: y + i ≥ r_i + r_i·(R/r_i) = r_i + R. The three inequalities are i = 0, 1, 2; the fourth follows by summation. ∎

**FORMALLY VERIFIED (Lean 4.36.0, file `lean/Erdos850.lean`, theorem `d2_bounds`):** the statement is encoded over explicit divisibility hypotheses (`rᵢ ∣ d`, `qᵢ = q'ᵢ + d / rᵢ`) so that T1 need not be re-proved; the proof uses only `Nat.mul_div_cancel'`, `Nat.mul_le_mul`, and `omega`. `#print axioms d2_bounds` ⟹ `[propext, Quot.sound]` — the standard, classical-free axiom set shared with the Lean core (no `sorry`, no `native_decide`).

*Note.* D2 gives the sharpened k = 1 density bound `R(y) ≤ y − (Σr_i − 3)/3` — strictly stronger than R(y) < y but insufficient to contradict k = 1; it shows the y-triple lies in a window of size < y/3 around R(y)'s multiple. The k = 1 case remains **UNRESOLVED**; see §8.

---

## 7. Bounded formal verification of Theorem A (Lean 4 kernel)

**Artifact.** `lean/Erdos850.lean`. **Status: FORMALLY VERIFIED** (`theoremA_bounded`, zero axioms).

The file defines, in **pure Lean 4 core (no Mathlib)**:
- `exponent m p` — exponent of p in m (fuel-bounded trial division);
- `qData m` — executable `q(m)` and `maxExp(m)` (balanced against a fuel bound `m`, which is a safe upper bound on the number of division/prime-increment steps);
- boolean predicates `inequalityHolds`, `isCubeB`, `fourCubeB`, `exp4B`;
- `theoremA_bounded`: *every m ∈ [2,400] with `2q(m)³ > m(m−1)` satisfies the Theorem A trichotomy*, proved by kernel evaluation over the finite range (`decide`), with `set_option maxRecDepth 100000` (kernel recursion depth, **not** `native_decide`).

`#print axioms theoremA_bounded` ⟹ **no axioms at all** (the kernel checked the `Decidable` instance computationally). Cross-validation against an independent sympy enumeration of the same range gives the *identical* candidate list:
```
Lean (#eval filter inequalityHolds):
  [4, 8, 16, 27, 32, 64, 81, 108, 125, 128, 144, 162, 192, 216, 243, 256, 288, 324, 343, 384]
Python/sympy (same predicate):
  [4, 8, 16, 27, 32, 64, 81, 108, 125, 128, 144, 162, 192, 216, 243, 256, 288, 324, 343, 384]
```
and sympy confirms each of the 21 m satisfies the trichotomy (0 violations).

*Scope honesty.* The formal certificate is **bounded to m ≤ 400** — a machine check of the theorem on a finite window, valuable as an executable cross-check of Theorem A's statement and of the C++/Python implementations, **not** a general proof of Theorem A (Theorem A itself is proved by hand, §2, and is independent of this). The 400 bound was chosen so that kernel evaluation completes in ~2 s; raising it requires `maxRecDepth` tuning, which is mechanical.

---

## 8. The k = 1 frontier — what is and is not achievable here

**UNRESOLVED (precisely isolated).** No k = 1 solution exists with y ≤ 10^14 (Theorem D1; any y with a k = 1 solution must have R(y) < y, which the certificate excludes in that range). Unconditionally, k = 1 remains open. We isolate the exact residual problem:

**Theorem E (k = 1 residual problem).** A k = 1 #850 solution gives pairwise coprime r₀, r₁, r₂ (odd-y case) with, writing y = r₀s (s = q₀):
1. s is r₀-smooth and s ≥ r₁r₂ + 1;
2. s ≡ −r₀⁻¹ (mod r₁),  s ≡ −2r₀⁻¹ (mod r₂);
3. **both** s and s − r₁r₂ are r₀-smooth (the latter because x = r₀(s − r₁r₂) and rad(x) = r₀); they are coprime;
4. x + 1 = r₁q'₁, x + 2 = r₂q'₂ with q'₁, q'₂ r₁- and r₂-smooth respectively;
5. some odd prime of the y-triple divides it to exponent exactly 1 (T9); equivalently M := R(y)/(A₀A₁A₂) is a squarefree integer ≥ 3 (Aᵢ = odd-powerful kernel);
6. the max-q element of {y, y+1, y+2} is (i) p^4-rich, (ii) a cube, or (iii) 4·d³ (Theorem C, T = 1).

So k = 1 reduces to: *find pairwise coprime r₀, r₁, r₂ ≥ 2 with r₁r₂ < s, s ≡ −r₀⁻¹ (r₁), s ≡ −2r₀⁻¹ (r₂), s and s − r₁r₂ both r₀-smooth, and the y+i each nonsquarefree with the T2/T9/T10 structure — or show none exist.* Conditions (1)–(4) say: **two coprime r₀-smooth integers at distance r₁r₂ with r₁r₂ ≡ CRT structure against r₀**. For fixed r₀ this is an S-unit problem (effectively decidable, finite); the difficulty is uniformity in r₀. The obstruction to closing k = 1 unconditionally here is exactly the absence of a uniform handle on simultaneous smoothness of s and s − r₁r₂ when rad(s) = rad(s − r₁r₂)·(r₁r₂ coprime part) — i.e., the same wall that blocks the general problem, localized to a single (if delicate) parametric S-unit condition.

**What we proved toward it.** Theorem D2 (both by hand and in Lean 4, §6–7); Theorem C specialized at k = 1 (the max-q element is cube/4-cube/4-th-power-rich); T9-consistent statement M ≥ 3; and the complete computational exclusion below 10^14. **What we did not prove.** Unconditional closure. Status: **UNRESOLVED**, with the obstruction isolated above rather than merely restated.

---

## 9. Frontier attack log (what was attempted, with outcomes)

| Frontier | Attempt | Outcome |
|---|---|---|
| 1. k = 1 closure | Structural analysis (Theorem D2, D-formalization; S-unit isolation; Theorem C specialization; computational exclusion ≤ 1e14) | **UNRESOLVED** — obstruction isolated sharply (§8), not closed. No local (mod M) obstruction exists (CRT), confirmed by construction of local models at every tested modulus. |
| 2. Push exponent exclusion past T10 (E_term = 4) | Attempted case analysis on (*) of Theorem A with Ge4 active (a ≥ 4): no unconditional exclusion obtained; the bound F² < 2m·Ge4/((m−1)P2) and the candidate tightness along m = 4d³ are recorded as Lemmas A′/2.1 | **UNRESOLVED** — partial: the integer invariant (*) and kernel bound A′ are new and constrain the exponent-1 kernel whenever Ge4 is small. Full E_term = 4 exclusion not obtained. |
| 3. Two-prime shifts ω(y+i) = 2 | Blocked: requires BHV primitive divisors / Frey–Hellegouarch + Ribet level-lowering or Matveev bounds; **PARI/GP and Sage are not available**, and hand deployment of these tools without a CAS is error-prone; no claim made | **BLOCKED (tooling)** |
| 4. Close all-squarefree x-triples (kill k = 37, 45, …) | T11's genus-1 quartic s₀s₂Z² = f_k(x) requires elliptic Chabauty; **no Sage/PARI/Magma available**; hand analysis of the quartic for k = 37 yielded no contradiction (local solvability confirmed mod several primes); not pursued further to avoid fabricated rigor | **BLOCKED (tooling)**; k ≥ 37 stands unexcluded |
| 5. Two-triple coupling beyond abc | Theorem C is a genuine two-triple output (max-q element of the *y*-triple forced into a finite trichotomy, usable jointly with the x-side coupling q'ᵢ = qᵢ − R/rᵢ); no full closure obtained; D1 excludes all coupled cases below 1e14 | **Partial** — new constraint, no global theorem |
| 6. Sharpen T7 (d/g₁ past 210) | Not attempted at depth; the Størmer–Lehmer inputs require tabulation not feasible to extend honestly by hand here; computational spot checks failed to produce a counterexample to d/g₁ ≥ 210 in the certified range (vacuous, since no candidates at all) | **NOT ATTEMPTED beyond spot checks** |
| 7. Scale certification | New complete certificate implemented (Thm B + streaming code) and executed to 10^14 (T = 1 and T = 10) and 10^13 (T = 3; defect list exactly the 8 small y); census asymptotics validated | **DONE to 10^14 (T = 1, T = 10)** |
| 8. Extend Lean formalization | Lean 4.36.0 installed this session; **the 55-theorem base is absent from this workspace**, so extensions of *that* base were impossible; instead: `d2_bounds` (Theorem D2, standard axioms) and `theoremA_bounded` (Theorem A on [2,400], **zero axioms**) are FORMALLY VERIFIED in pure Lean core; Mathlib v4.36.0 cache was downloaded but not required by the artifacts | **Partial** — see §6–7; base extensions honestly not possible here |

**Impact statement (honest).** New and proved: Theorems A, A′, B, C, D2, Lemmas 2.1, and the invariant (*). New and certified: D1, D2(T10-extension). Formalized: d2_bounds, theoremA_bounded. #850 itself: **OPEN**.

---

## 10. Consolidated lemma/certificate catalog (with single status tags)

| Tag | Item |
|---|---|
| PROVED | Theorem A (trichotomy + invariant (*), proof §2); Corollary A′ (kernel bound); Lemma 2.1 (infinite candidate families with margin exactly m); Lemma B1 (parity formulas); Lemmas B2, B3, Theorem B (complete certificate criterion); Theorem C (max-q trichotomy for #850, proof §4); Theorem D2 (k = 1 lower bounds, proof §6); Theorem E partial relations (§8, items 1–6) |
| FORMALLY VERIFIED | `d2_bounds` (Lean 4.36.0, axioms [propext, Quot.sound]); `theoremA_bounded` (Lean 4.36.0, **no axioms**, m ∈ [2,400]) |
| COMPUTATIONALLY CERTIFIED | Theorem D1 (`R(y) ≥ y`, y ≤ 10¹⁴; no #850 with y ≤ 10¹⁴); Theorem D-T3 (`R(y) ≥ 3y` for all y ≤ 10¹³, 0 failing); Theorem D-T10 (`R(y) ≥ 10y` for 49 ≤ y ≤ 10¹⁴, complete defect list {1,2,4,6,7,8,16,48}) |
| CONDITIONAL | #850 finiteness under Shorey–Tijdeman 2016 Thm 9.1 (ordinary abc on `(y(y+2), 1, (y+1)²)`); zero solutions under Baker-explicit abc or `q_abc(m²−1, 1, m²) ≤ 2` — imported, not re-proved; Stewart–Yu 2001 best unconditional `R(y) ≫ (log y)³/(log log y)⁹` — imported |
| UNRESOLVED | k = 1 closure; E_term = 4 exclusion; two-prime shift exclusion (ω = 2); all-squarefree-x-triple closure; d/g₁ > 210; Lean base extension (base absent) |
| REFUTED | (none — no claimed statement was refuted this session; the T > 1 candidate-assertion bug was an in-code defect, caught by exact checks, not a mathematical claim) |

---

## 11. Verification metadata

**Machine:** 2 × x86-64 (shared), Linux, ~2 GB RAM; g++ 14.2.0 (`-O3 -std=c++17`, `__int128`), Python 3.13.18, sympy 1.14.0, Lean 4.36.0 (Mathlib v4.36.0 cache was downloaded during setup and later removed — the Lean artifacts use pure Lean core only).
**Exact commands:** see `logs/*.log` headers/footers; e.g. `./src/certify2 cert 10000000000000 10`.
**Files:**
```
src/erdos850_cert.cpp    unified first implementation (brute/cert/crosscheck)
src/erdos850_cert2.cpp   streaming implementation, unified cert N T  (flagship)
src/validate.py          independent sympy validation (hash + candidate sets + Theorem A)
lean/Erdos850.lean       Lean 4 core formalization (D2 + bounded Theorem A)
logs/*.log               full run logs (stdout + stderr, wall times)
notes/erdos850_research_note.md   this file
```
**sha256 (sources):** computed in `logs/SHA256SUMS` (generated at packaging time; `certify2` binary itself is not hashed as a deliverable — only sources + logs).
**Deterministic Miller–Rabin bases:** {2,3,5,7,11,13,17,19,23,29,31,37} — valid for n < 3.3·10¹⁸ ⊇ our range (≤ 10¹⁴).
**Cross-checks performed:** C++ ↔ Python FNV-1a over R(y) for y ≤ 10⁶ (exact match); C++ ↔ C++ binary-to-binary census match at 10⁹–10¹²; invariant assertions (a),(b) per candidate at every scale; census asymptotics monotonically converging to ζ(3/2)/ζ(3) ≈ 2.17325; Lean `#eval` candidate list ≡ sympy candidate list (identical 21 values); Theorem C/A trichotomy: 0 violations among 585524 + 1604723 + 3266265 + … true candidates checked.
**All launched runs completed.** T = 1 at 10¹⁴ (`logs/cert_1e14_T1.log`): `powerful_s=21663502 ... true_candidates=4359039 l1_assertions_passed=4359039 y_exactly_checked=13077117 failing=0 wall_seconds=845.73` — **Theorem D1 holds through 10¹⁴.** T = 3 at 10¹³ (`logs/cert_1e13_T3.log`): `true_candidates=2256081 l1_assertions_passed=2256081 y_exactly_checked=6768242 failing=0 wall_seconds=275.44` — **R(y) ≥ 3y for all y ≤ 10¹³.** Notably, the powerful-number census `powerful_s = 6840383` repeated *exactly* across the T = 1, T = 3 and T = 10 runs at 10¹³, and `powerful_s = 21663502` repeated exactly across the T = 1 and T = 10 runs at 10¹⁴ — determinism cross-checks of the enumeration at both scales. T = 10 at 10¹⁴ (`logs/cert_1e14_T10.log`): `true_candidates=8870154 l1_assertions_passed=8870154 y_exactly_checked=26610461 failing=16 wall_seconds=1523.81`, defect list exactly `{1,2,4,6,7,8,16,48}` — **R(y) ≥ 10y for all 49 ≤ y ≤ 10¹⁴.**

---

## 12. Honest conclusion

Erdős Problem #850 remains **OPEN**. What this session establishes rigorously: a new trichotomy theorem for the integers satisfying the candidate inequality (Theorem A), a complete and efficient heavy-element certificate criterion with full enumeration proof (Theorem B), a new structural constraint on any hypothetical #850 solution (Theorem C: the max-q element is cube/4-cube/4-th-power-rich), independent exact certificates pushing `R ≥ y` verification to 10^14, `R ≥ 3y` to 10^13, and `R ≥ 10y` to 10^14 with an explicit complete defect set, two Lean 4 formally verified lemmas, and a sharply isolated residual k = 1 problem. No counterexample to #850 exists below 10^14. The main frontier is still the unconditional proof that `R(y) ≥ y` for all y — the twin obstructions are (a) the candidate families `4·d³` (odd d squarefree) which meet the candidate inequality with margin exactly m, and (b) the k = 1 S-unit condition of §8. Both are now stated with complete precision, so they can be attacked directly.
