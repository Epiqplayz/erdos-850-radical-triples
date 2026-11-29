<!-- Author: Nawaf Mujtaba (Project OMEGA-850) -->

# Erdős #850: a stronger multiplier bound in the all-squarefree lower-triple branch

## Main result

**Status: PROVED, conditional only on the supplied unconditional theorem T11.**

If a hypothetical solution \\(1\\le x<y\\) to Erdős Problem #850 has
\\(x,x+1,x+2\\) all squarefree, then

\\[
\\boxed{k=\\frac{y-x}{R(y)}\\ge181.}
\\]

This improves the supplied T11 bound \\(k\\ge37\\). It does not address solutions for which at least one of \\(x,x+1,x+2\\) is nonsquarefree.

## Exact identities

Assume the lower triple is squarefree. T11 gives \\(x\\equiv1\\pmod4\\) and
\\(R(y)=x(x+1)(x+2)\\). Set

\\[
h_i=\\frac{y+i}{x+i}=1+\\frac{kR(y)}{x+i}.
\\]

Then

\\[
\\begin{aligned}
h_0&=1+k(x+1)(x+2),\\\\
h_1&=1+kx(x+2)=k(x+1)^2-(k-1),\\\\
h_2&=1+kx(x+1).
\\end{aligned}
\\]

The T11 support conditions become

\\[
\\begin{aligned}
\\operatorname{rad}(h_0)&\\mid\\gcd(x,2k+1),\\\\
\\operatorname{rad}(h_1)&\\mid\\gcd(x+1,k-1),\\\\
\\operatorname{rad}(h_2)&\\mid\\gcd(x+2,2k+1).
\\end{aligned}
\\]

In particular, the three \\(h_i\\) are pairwise coprime; \\(h_0,h_2>1\\); and, writing \\(c=2k+1\\), their endpoint prime supports are disjoint subsets of the prime support of \\(c\\). Also,

\\[
\\boxed{h_0+h_2=2(h_1+k)},\\qquad
\\boxed{h_0h_2=h_1^2+k(h_1+1)}.
\\]

Since \\(x=4t+1\\),

\\[
x(x+2)=16t(t+1)+3\\equiv3\\pmod{32},
\\]

so

\\[
\\boxed{h_1\\equiv1+3k\\pmod{32}.}
\\]

We repeatedly use the exact valuation fact: if a prime \\(\ell\\mid h_1\\), then \\(\ell\mid x+1\\). If additionally \\(v_\ell(k-1)=1\\), then

\\[
v_\ell(h_1)=v_\ell(k(x+1)^2-(k-1))=1,
\\]

because the first term is divisible by \\(\ell^2\\) and the second has valuation exactly one.

## The seven T11 candidates below 100

T11 already narrows \\(k<100\\) to \\(37,45,61,76,77,85,93\\). Each is impossible:

* **\\(k=37\\).** Here \\(c=75=3\\cdot5^2\\), and \\(h_1\\) is supported on \\(\\{2,3\\}\\). Since \\(h_1\\equiv16\\pmod{32}\\), \\(v_2(h_1)=4\\). But \\(h_1\\ge1+3k=112>16\\), so \\(3\mid h_1\\), hence \\(3\mid x+1\\). Both endpoint factors \\(h_0,h_2>1\\) would then be supported only on 5, contradicting their coprimality.

* **\\(k=45\\).** Here \\(k-1=2^2\\cdot11\\), \\(c=7\\cdot13\\), and \\(h_1\\) is supported on \\(\\{2,11\\}\\). The congruence \\(h_1\\equiv8\\pmod{32}\\) gives \\(v_2(h_1)=3\\). Since \\(h_1\\ge136\\), 11 divides \\(h_1\\). Thus 11 divides \\(x+1\\), and the valuation fact gives \\(v_{11}(h_1)=1\\). Hence \\(h_1=8\\cdot11=88<136\\), a contradiction.

* **\\(k=61\\).** Here \\(k-1=2^2\\cdot3\\cdot5\\), \\(c=3\\cdot41\\), and \\(h_1\\equiv24\\pmod{32}\\), so \\(v_2(h_1)=3\\). Since \\(h_1\\ge184>8\\), it has an odd prime factor. If that factor is 3, then both endpoint supports would be forced to use 41, impossible. Therefore 5 divides \\(h_1\\); the valuation fact gives \\(v_5(h_1)=1\\), so \\(h_1=8\\cdot5=40<184\\), a contradiction.

* **\\(k=76\\).** Here \\(c=3^2\\cdot17\\). Since \\(h_0,h_2>1\\) have disjoint supports, one is \\(3^a\\) and the other \\(17^b\\). Each \\(h_i\\equiv1\\pmod{76}\\), and \\(\\operatorname{ord}_{76}(3)=18\\), so \\(18\mid a\\), in particular \\(27\mid3^a\\). If \\(h_0=3^a\\), write \\(x=3u\\). Then
  \\[
  h_0=1+76(3u+1)(3u+2)=9(17+76u(u+1)),
  \\]
  whose parenthesis is nonzero modulo 3 (it is 2 or 1). Thus \\(v_3(h_0)=2\\), contradiction. If \\(h_2=3^a\\), write \\(x+2=3u\\) and similarly
  \\[
  h_2=9(17+76u(u-1)),
  \\]
  again with parenthesis nonzero modulo 3. Contradiction.

* **\\(k=77\\).** Here \\(k-1=2^2\\cdot19\\), \\(c=5\\cdot31\\), and \\(h_1\\equiv8\\pmod{32}\\), so \\(v_2(h_1)=3\\). Since \\(h_1\\ge232>8\\), 19 divides \\(h_1\\). The valuation fact gives \\(v_{19}(h_1)=1\\), so \\(h_1=8\\cdot19=152<232\\), contradiction.

* **\\(k=85\\).** Here \\(k-1=2^2\\cdot3\\cdot7\\), \\(c=3^2\\cdot19\\), and \\(32\mid h_1\\). If 3 divided \\(h_1\\), both endpoints would be forced to use 19, impossible. Thus \\(h_1=2^a7^b\\), with \\(a\\ge5\\). If \\(b>0\\), then 7 divides \\(x+1\\), and the valuation fact gives \\(v_7(h_1)=1\\), so \\(b=1\\). Since \\(h_1\\equiv1\\pmod{85}\\), this yields \\(2^a\\equiv73\\pmod{85}\\), impossible: the powers of 2 modulo 85 are \\(1,2,4,8,16,32,64,43\\). Hence \\(b=0\\), and \\(2^a\\equiv1\\pmod{85}\\) forces \\(8\mid a\\); so \\(64\mid h_1\\). The endpoint factors are one power of 3 and one power of 19. From their congruences modulo 85 and the cross-congruence modulo 19 (or 3 in the reversed orientation), the exponent of 3 is a multiple of \\(\\operatorname{lcm}(16,18)=144\\), while the exponent of 19 is a multiple of 8. Thus modulo 64 the 3-power is 1 and the 19-power is either 1 or 33. Hence \\(h_0+h_2\\equiv2\\) or \\(34\\pmod{64}\\). But \\(h_0+h_2=2(h_1+85)\\equiv170\\equiv42\\pmod{64}\\), contradiction.

* **\\(k=93\\).** Here \\(k-1=2^2\\cdot23\\), \\(c=11\\cdot17\\), and \\(h_1\\equiv24\\pmod{32}\\), so \\(v_2(h_1)=3\\). Since \\(h_1\\ge280>8\\), 23 divides \\(h_1\\). Then \\(v_{23}(h_1)=1\\), giving \\(h_1=8\\cdot23=184<280\\), contradiction.

Thus no T11 candidate below 100 survives.

## The interval 100 <= k <= 180

For each \\(k\\), T11 requires a prime \\(p\\) with \\(v_p(k-1)=2\\) and
\\(\\omega((2k+1)/p^{v_p(2k+1)})\\ge2\\). Exact trial division gives precisely the following candidates in this interval:

| \\(k\\) | \\(k-1\\) | \\(2k+1\\) | eligible \\(p\\) |
|---:|---:|---:|---:|
| 101 | \\(2^2 5^2\\) | \\(7\\cdot29\\) | 2, 5 |
| 109 | \\(2^2 3^3\\) | \\(3\\cdot73\\) | 2 |
| 117 | \\(2^2\\cdot29\\) | \\(5\\cdot47\\) | 2 |
| 122 | \\(11^2\\) | \\(5\\cdot7^2\\) | 11 |
| 127 | \\(2\\cdot3^2\\cdot7\\) | \\(3\\cdot5\\cdot17\\) | 3 |
| 133 | \\(2^2\\cdot3\\cdot11\\) | \\(3\\cdot89\\) | 2 |
| 148 | \\(3\\cdot7^2\\) | \\(3^3\\cdot11\\) | 7 |
| 149 | \\(2^2\\cdot37\\) | \\(13\\cdot23\\) | 2 |
| 151 | \\(2\\cdot3\\cdot5^2\\) | \\(3\\cdot101\\) | 5 |
| 157 | \\(2^2\\cdot3\\cdot13\\) | \\(3^2\\cdot5\\cdot7\\) | 2 |
| 170 | \\(13^2\\) | \\(11\\cdot31\\) | 13 |
| 172 | \\(3^2\\cdot19\\) | \\(3\\cdot5\\cdot23\\) | 3 |

The case \\(k=100\\) is excluded because \\(k-1=3^2\\cdot11\\), so the only possible \\(p\\) is 3, but \\( (2k+1)/3=67\\) has only one distinct prime factor.

### Direct exclusions from the middle factor \\(h_1\\)

* **\\(k=109\\).** \\(h_1\\) is supported on \\(\\{2,3\\}\\), \\(h_1\\equiv8\\pmod{32}\\), and \\(h_1\\ge328\\). Thus 3 divides \\(h_1\\), so both endpoints would have to be supported only on 73, impossible.

* **\\(k=122\\).** Since \\(k-1=11^2\\), \\(h_1=11^a\\). But \\(h_1\\equiv1+3k=15\\pmod{32}\\), whereas the powers of 11 modulo 32 are \\(1,11,25,19,17,27,9,3\\), never 15.

* **\\(k=133\\).** \\(h_1\\equiv16\\pmod{32}\\), so \\(v_2(h_1)=4\\), and \\(h_1\\ge400\\). Its support is in \\(\\{2,3,11\\}\\). If 3 divides it, both endpoints would be forced to use 89, impossible. Therefore 11 divides it; since \\(v_{11}(k-1)=1\\), \\(v_{11}(h_1)=1\\), forcing \\(h_1=16\\cdot11=176<400\\).

* **\\(k=148\\).** The support of \\(h_1\\) is in \\(\\{3,7\\}\\). If 3 divides it, both endpoints would be forced to use 11, impossible. Hence \\(h_1=7^a\\). But \\(h_1\\equiv29\\pmod{32}\\), whereas powers of 7 modulo 32 are \\(1,7,17,23\\).

* **\\(k=151\\).** Here \\(h_1\\equiv6\\pmod{32}\\), so \\(v_2(h_1)=1\\), and \\(h_1\\ge454\\). If 3 divides \\(h_1\\), both endpoints would be forced to use 101, impossible. Hence \\(h_1=2\\cdot5^a\\). Modulo 16 this requires \\(5^a\\equiv3\\pmod{16}\\), but the powers of 5 modulo 16 are \\(1,5,9,13\\).

* **\\(k=170\\).** Here \\(k-1=13^2\\), hence \\(h_1=13^a\\). But \\(h_1\\equiv31\\pmod{32}\\), whereas the powers of 13 modulo 32 are \\(1,13,9,21,17,29,25,5\\).

* **\\(k=172\\).** T11 forces \\(3\mid x+1\\), and the support of \\(h_1\\) is in \\(\\{3,19\\}\\). Also \\(h_1\\equiv5\\pmod{32}\\). If 19 does not divide it, this contradicts the powers of 3 modulo 32. If 19 divides it, the valuation fact gives \\(v_{19}(h_1)=1\\), so \\(h_1=19\\cdot3^a\\), requiring \\(3^a\\equiv7\\pmod{32}\\); again impossible.

### Endpoint-power congruence exclusions

If \\(c=2k+1\\) has exactly two distinct prime divisors \\(p,q\\), then \\(h_0,h_2>1\\) and their supports are disjoint subsets of \\(\\{p,q\\}\\). Thus, in some order, \\(h_0=p^a\\), \\(h_2=q^b\\). Because \\(h_0\\equiv1\\pmod{kq}\\) and \\(h_2\\equiv1\\pmod{kp}\\),

\\[
a\\equiv0\\pmod{L_0},\quad L_0=\\operatorname{lcm}(\\operatorname{ord}_k(p),\\operatorname{ord}_q(p)),
\\]
\\[
b\\equiv0\\pmod{L_2},\quad L_2=\\operatorname{lcm}(\\operatorname{ord}_k(q),\\operatorname{ord}_p(q)).
\\]

The following exact calculations give the residue sets modulo 64. Swapping \\(h_0,h_2\\) swaps the two sets but does not change their sumset.

| \\(k\\) | endpoint bases \\(p,q\\) | \\(L_0,L_2\\) | \\(p^{L_0t}\\bmod64\\) | \\(q^{L_2t}\\bmod64\\) | possible sums mod 64 | required sum |
|---:|---:|---:|---|---|---|---:|
| 101 | 7, 29 | 700, 100 | \\(\\{1,33\\}\\) | \\(\\{1,17,33,49\\}\\) | \\(\\{2,18,34,50\\}\\) | 42 |
| 117 | 5, 47 | 276, 12 | \\(\\{1,17,33,49\\}\\) | \\(\\{1\\}\\) | \\(\\{2,18,34,50\\}\\) | 42 |
| 127 | 5, 17 | 336, 252 | \\(\\{1\\}\\) | \\(\\{1\\}\\) | \\(\\{2\\}\\) | 58 |
| 149 | 13, 23 | 1628, 444 | \\(\\{1,17,33,49\\}\\) | \\(\\{1,33\\}\\) | \\(\\{2,18,34,50\\}\\) | 42 |
| 157 | 5, 7 | 156, 52 | \\(\\{1,17,33,49\\}\\) | \\(\\{1,33\\}\\) | \\(\\{2,18,34,50\\}\\) | 42 |

Here the required sum is \\(2(h_1+k)\\bmod64\\), obtained from \\(h_0+h_2=2(h_1+k)\\) and \\(h_1\\equiv1+3k\\pmod{32}\\). For \\(k=101,117,149\\), this target is 42. For \\(k=127,157\\), the target is 58 and 42 respectively. In every row the required residue is absent from the possible-sum set.

The endpoint bases for the last two rows are justified as follows. For \\(k=127\\), T11 selects 3, so \\(3\mid x+1\\), leaving only 5 and 17 for the endpoints. For \\(k=157\\), \\(h_1\\) is supported on \\(\\{2,3,13\\}\\). The congruence \\(h_1\\equiv24\\pmod{32}\\) and lower bound \\(h_1\\ge472\\) force an odd factor; if 13 divides \\(h_1\\), then \\(v_{13}(h_1)=1\\) and \\(h_1=8\\cdot13=104\\), impossible. Thus 3 divides \\(h_1\\), leaving only 5 and 7 for the endpoints.

This eliminates all 12 candidates in \\(100\\le k\\le180\\).

## Finite candidate enumeration code

The candidate table above was generated by exact trial division, independently in Python and C++17. Both programs scanned every integer \\(100\\le k\\le180\\), tested each prime with \\(v_p(k-1)=2\\), removed the full \\(p\\)-part of \\(2k+1\\), and checked that at least two distinct primes remained.

Python source: `omega850_t11_candidates.py`.
C++17 source: `omega850_t11_candidates.cpp`.

Both implementations returned exactly the same 12 rows and `COUNT 12`. Neither uses floating-point arithmetic.

## Conclusion

All T11 candidates below 100 are eliminated by the first case list; k=100 fails T11's prime condition; the 12 T11-compatible values in \\(100\\le k\\le180\\) are eliminated above. Therefore

\\[
\\boxed{x,x+1,x+2\\text{ all squarefree}\\implies k\\ge181.}
\\]

**Theorem status: PROVED** (using T11 as an assumed established baseline; the finite candidate enumeration is additionally reproducible by two independent exact implementations).

## First unresolved multiplier

The first T11-compatible value not eliminated here is \\(k=181\\). In that case \\(k-1=2^2\\cdot3^2\\cdot5\\), \\(2k+1=3\\cdot11^2\\). The endpoint supports must be one power of 3 and one power of 11. Since a factor 3 in \\(h_1\\) would force both endpoints to use 11, \\(h_1\\) is supported on \\(\\{2,5\\}\\). The congruence modulo 32 gives \\(32\mid h_1\\), and the valuation fact gives

\\[
h_1=2^a\\quad\\text{or}\\quad h_1=5\\cdot2^a.
\\]

Using \\(h_1\\equiv1\\pmod{181}\\), \\(\\operatorname{ord}_{181}(2)=180\\), and \\(2^{24}\\equiv145\\pmod{181}\\), these reduce to

\\[
 a\\equiv0\\pmod{180}\\quad\\text{or}\\quad a\\equiv24\\pmod{180},
\\]

respectively. This is a necessary reduction, not a contradiction; \\(k=181\\) remains unresolved by the present argument.

## Tool availability

Python 3 and C++17 were available and used. Lean 4/Lake/Elan, SageMath, PARI/GP, and Magma were not installed, so no formal-compilation claim is made.
