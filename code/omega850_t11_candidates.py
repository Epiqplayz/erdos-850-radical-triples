#!/usr/bin/env python3
# Author: Nawaf Mujtaba (Project OMEGA-850)
"""Exact trial-division enumeration of T11-compatible k in [100, 180]."""

def factor(n: int) -> dict[int, int]:
    if n < 1:
        raise ValueError("factorization requires n >= 1")
    out: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def t11_primes(k: int) -> list[int]:
    c = 2 * k + 1
    fc = factor(c)
    out = []
    for p, exponent in factor(k - 1).items():
        if exponent != 2:
            continue
        residual = c // (p ** fc.get(p, 0))
        if len(factor(residual)) >= 2:
            out.append(p)
    return out


if __name__ == "__main__":
    rows = []
    for k in range(100, 181):
        ps = t11_primes(k)
        if ps:
            rows.append((k, factor(k - 1), factor(2 * k + 1), ps))
    for row in rows:
        print(row)
    print("COUNT", len(rows))
