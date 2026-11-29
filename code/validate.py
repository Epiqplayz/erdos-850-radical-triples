#!/usr/bin/env python3
# Author: Nawaf Mujtaba (Project OMEGA-850)
"""Independent validation (sympy) of the C++ heavy-element certificate.

Checks, for K given on the command line (default 1_000_000):
  1. C++ brute R(y) sequence == Python exact R(y) sequence (FNV-1a hash match)
  2. The set of m <= K+2 with q(m)^3 > m(m-1)/2 equals the true-candidate set logic
  3. Theorem A trichotomy holds for EVERY such m
  4. No y <= K has R(y) < y
"""
import sys, hashlib
from sympy import factorint
from math import gcd, isqrt

K = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000

def rad_of(fac):
    r = 1
    for p in fac: r *= p
    return r

def q_of(fac):
    q = 1
    for p, a in fac.items():
        if a >= 2:
            q *= p ** (a - 1)
    return q

FNV_MASK = (1 << 64) - 1
h = 1469598103934665603
MOD = 18446744073709551557  # 2^64 - 59
bad = 0
cand_ms = []
min_ratio = None
argmin = None
for y in range(1, K + 1):
    f0 = factorint(y); f1 = factorint(y + 1); f2 = factorint(y + 2)
    r0, r1, r2 = rad_of(f0), rad_of(f1), rad_of(f2)
    R = r0 * r1 * r2
    if y % 2 == 0: R //= 2
    Rv = R % MOD
    for b in range(8):
        h ^= (Rv >> (8 * b)) & 0xFF
        h = (h * 1099511628211) & FNV_MASK
    ratio = R / y
    if min_ratio is None or ratio < min_ratio:
        min_ratio, argmin = ratio, y
    if R < y:
        bad += 1
        print(f"Python-detected counterexample y={y}")
    if y == 1 or y + 2 <= K + 2:
        pass
print(f"PY-BRUTE K={K} bad={bad} minRatio(R/y)={min_ratio:.6f} at y={argmin}")
print(f"PY-CROSSCHECK K={K} FNV1a=0x{h:016x}")

# independent candidate enumeration: every m <= K+2 with q(m)^3 > m(m-1)/2
M = K + 2
cand = []
for m in range(2, M + 1):
    f = factorint(m)
    q = q_of(f)
    if q > 1 and q * q * q > m * (m - 1) // 2:
        cand.append((m, f, q))
print(f"PY-CANDIDATES m<= {M} with q(m)^3 > m(m-1)/2: {len(cand)}")
badA = 0
for m, f, q in cand:
    maxexp = max(f.values())
    exp4 = maxexp >= 4
    c3 = round(m ** (1 / 3))
    is_cube = any(c * c * c == m for c in (int(m ** (1 / 3)) - 1, int(m ** (1 / 3)), int(m ** (1 / 3)) + 1))
    four_cube = (m % 4 == 0) and any(d * d * d * 4 == m for d in (int((m // 4) ** (1 / 3)) - 1, int((m // 4) ** (1 / 3)), int((m // 4) ** (1 / 3)) + 1))
    if not (exp4 or is_cube or four_cube):
        badA += 1
        print(f"THEOREM A VIOLATION m={m} factor={f}")
print(f"THEOREM A trichotomy violations: {badA}")
# cross-check: every true candidate y in {m-2,m-1,m} is checked => count distinct y <= K covered
covered = set()
for m, f, q in cand:
    for y in (m, m - 1, m - 2):
        if 1 <= y <= K: covered.add(y)
print(f"distinct y<=K with a qualifying m (must all be exactly verified): {len(covered)}")
