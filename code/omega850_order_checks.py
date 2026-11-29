#!/usr/bin/env python3
# Author: Nawaf Mujtaba (Project OMEGA-850)
"""Exact repeated-multiplication checks for the order/residue table in the note."""
from math import gcd

def order(a: int, m: int) -> int:
    if gcd(a, m) != 1:
        raise ValueError("base and modulus must be coprime")
    x = 1
    for n in range(1, 2*m + 1):
        x = (x*a) % m
        if x == 1:
            return n
    raise AssertionError("order search bound unexpectedly exceeded")

def subgroup(base: int, exponent_step: int, modulus: int) -> list[int]:
    x = pow(base, exponent_step, modulus)
    vals = {1}
    y = x
    while y not in vals:
        vals.add(y)
        y = (y*x) % modulus
    return sorted(vals)

checks = [
    (101, 7, 29, 700, 100, [1,33], [1,17,33,49]),
    (117, 5, 47, 276, 12, [1,17,33,49], [1]),
    (127, 5, 17, 336, 252, [1], [1]),
    (149, 13, 23, 1628, 444, [1,17,33,49], [1,33]),
    (157, 5, 7, 156, 52, [1,17,33,49], [1,33]),
]
for k,p,q,L0,L2,S0,S2 in checks:
    assert L0 == __import__('math').lcm(order(p,k), order(p,q))
    assert L2 == __import__('math').lcm(order(q,k), order(q,p))
    got0 = subgroup(p,L0,64)
    got2 = subgroup(q,L2,64)
    assert got0 == S0, (k, got0, S0)
    assert got2 == S2, (k, got2, S2)
    sums = sorted({(u+v)%64 for u in got0 for v in got2})
    target = (2 + 8*k) % 64
    assert target not in sums, (k, sums, target)
    print(f"k={k}: orders L=({L0},{L2}); residues=({got0},{got2}); sums={sums}; target={target}; PASS")

# Other small order facts used in the hand cases.
extra = [(76,3,18),(85,3,16),(85,19,8),(19,3,18),(64,3,16),(64,19,16),
         (101,7,100),(29,7,7),(101,29,100),(7,29,1),
         (117,5,12),(47,5,46),(117,47,12),(5,47,4),
         (127,5,42),(17,5,16),(127,17,63),(5,17,4),
         (149,13,148),(23,13,11),(149,23,148),(13,23,6),
         (157,5,156),(7,5,6),(157,7,52),(5,7,4)]
for m,a,want in extra:
    got=order(a,m)
    assert got == want, (m,a,got,want)
print(f"extra order checks: {len(extra)} PASS")
