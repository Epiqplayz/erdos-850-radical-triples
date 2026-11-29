#!/usr/bin/env python3
# Author: Nawaf Mujtaba (Project OMEGA-850)
"""Exact modular certificate for the seven T11 candidate multipliers k<100.

For an all-squarefree lower triple, T11 implies that q0 and q2 are
coprime, >1, and supported on the primes dividing 2*k+1.  For the seven
candidates below, 2*k+1 has exactly two distinct prime divisors.  Hence
q0=p^a and q2=q^b in some order, and they must satisfy

    (p^a-q^b)^2 = 2*k*(p^a+q^b-2).

The finite residue-cycle check below proves that this equation has no
solution for each listed k.  Multiplication modulo m is deterministic, so
stopping when a residue repeats enumerates every p^a (a>=1) modulo m.
"""

CANDIDATES = (
    (37, 3, 5, 27),
    (45, 7, 13, 1421),
    (61, 3, 41, 9),
    (76, 3, 17, 27),
    (77, 5, 31, 2525),
    (85, 3, 19, 189),
    (93, 11, 17, 8349),
)


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def exact_two_prime_factorization(n: int, p: int, q: int) -> bool:
    if p == q or not is_prime(p) or not is_prime(q):
        return False
    for base in (p, q):
        while n % base == 0:
            n //= base
    return n == 1


def power_cycle(base: int, modulus: int) -> list[int]:
    """Return all residues base^e mod modulus for e>=1, once each."""
    seen: set[int] = set()
    residues: list[int] = []
    value = 1
    while True:
        value = (value * base) % modulus
        if value in seen:
            return residues
        seen.add(value)
        residues.append(value)


def residue_obstruction(k: int, p: int, q: int, modulus: int) -> tuple[int, int, int]:
    assert exact_two_prime_factorization(2 * k + 1, p, q)
    ps = power_cycle(p, modulus)
    qs = power_cycle(q, modulus)
    hits = 0
    for u in ps:
        for v in qs:
            f = (u - v) ** 2 - 2 * k * (u + v - 2)
            if f % modulus == 0:
                hits += 1
    return len(ps), len(qs), hits


def main() -> None:
    total = 0
    for k, p, q, modulus in CANDIDATES:
        lp, lq, hits = residue_obstruction(k, p, q, modulus)
        checked = lp * lq
        total += checked
        assert hits == 0
        print(
            f"k={k} p={p} q={q} modulus={modulus} "
            f"cycle_p={lp} cycle_q={lq} checked={checked} hits={hits}"
        )
    print(f"candidates={len(CANDIDATES)} total_pairs_checked={total} all_obstructed=yes")


if __name__ == "__main__":
    main()
