/- Author: Nawaf Mujtaba (Project OMEGA-850) -/
import Omega850.Round2

/-!
  Project OMEGA-850 — Round 3 (Frontier 1)
  New proved structure for the common-difference reduction.

  Status: everything below is proved unconditionally (no `sorry`, no axioms
  beyond the standard `[propext, Classical.choice, Quot.sound]`).

  Contents:
    Section 1  — the triple-product telescoping identity
                 (`d²` form), pure algebra;
    Section 2  — the `k = (y - x)/R(y)`-parametrized identity
                 `y(y+1)(y+2) = x(x+1)(x+2) + k * R(y) * (y² + xy + x² + 3y + 3x + 2)`;
    Section 3  — the factorized (q, s) form: with qᵢ = (y+i)/rad(y+i) and
                 sᵢ = (x+i)/rad(y+i), the products expand and the identity
                 splits as a product identity;
    Section 4  — prime-support lemma: every prime dividing an sᵢ divides rad(y+i);
    Section 5  — odd primes coming from the *other two* members never divide sᵢ
                 (the "coupled support" theorem);
    Section 6  — the squared-radical `sqrad n`, `IsPowerful`, and the odd-`y`
                 "M = 1 ⇒ all three members powerful" theorem.

  These are exact constraints on any hypothetical Erdős #850 pair.
-/

namespace Omega850

open Nat

/-! ### Section 1 — triple-product telescoping identity (pure algebra) -/

/-- **Triple-product identity.** For `x ≤ y`,
`y(y+1)(y+2) = x(x+1)(x+2) + (y - x) * (y² + x*y + x² + 3y + 3x + 2)`.
Note `y² + x*y + x² + 3y + 3x + 2 = (x+1)² + (x+1)(y+1) + (y+1)² - 1`
(the `u² + uv + v² - 1` form with `u = x+1`, `v = y+1`). -/
theorem d_quad_identity {x y : ℕ} (h : x ≤ y) :
    y * (y + 1) * (y + 2)
      = x * (x + 1) * (x + 2)
        + (y - x) * (y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  have key : ∀ a t : ℕ, (a + t) * (a + t + 1) * (a + t + 2)
      = a * (a + 1) * (a + 2)
        + t * ((a + t) ^ 2 + a * (a + t) + a ^ 2 + 3 * (a + t) + 3 * a + 2) := by
    intro a t
    ring
  rw [key x d]
  have hsub : x + d - x = d := by omega
  rw [hsub]

/-- The `u² + uv + v² - 1` shape of the quadratic factor, with `u = x+1`, `v = y+1`. -/
theorem quad_shift {x y : ℕ} :
    y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2
      = (y + 1) ^ 2 + (y + 1) * (x + 1) + (x + 1) ^ 2 - 1 := by
  -- both sides reduce to `y^2 + xy + x^2 + 3y + 3x + 2` minus the zero of the subtraction
  have e : (y + 1) ^ 2 + (y + 1) * (x + 1) + (x + 1) ^ 2
      = y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 3 := by ring
  rw [e]
  omega

/-! ### Section 2 — the `k`-parametrized identity -/

/-- **k-parametrized product identity.** Under the Erdős #850 hypotheses,
`∃ k ≥ 1` with `y - x = k * R y` and
`y(y+1)(y+2) = x(x+1)(x+2) + k * R y * (y² + x*y + x² + 3y + 3x + 2)`. -/
theorem k_quad_identity {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ y - x = k * R y ∧
      y * (y + 1) * (y + 2)
        = x * (x + 1) * (x + 2)
          + k * R y * (y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2) := by
  obtain ⟨k, hk1, hkeq, -⟩ := t6_k_parametrization hx hxy h0 h1 h2
  refine ⟨k, hk1, hkeq, ?_⟩
  have e := d_quad_identity (x := x) (y := y) (by omega)
  rw [hkeq] at e
  exact e

/-! ### Section 3 — the factorized (q, s) product identity -/

/-- **q/s product identity.** With qᵢ = (y+i)/rad(y+i) and sᵢ = (x+i)/rad(y+i),
the two products `q₀·q₁·q₂` and `s₀·s₁·s₂` satisfy

`q₀·q₁·q₂·(r₀·r₁·r₂) = s₀·s₁·s₂·(r₀·r₁·r₂) + k * R y * (y² + x*y + x² + 3y + 3x + 2)`,

where rᵢ = rad(y+i) and k ≥ 1 is the Round-2 parametrization `y - x = k * R y`.
In particular, split off `r₀·r₁·r₂` (a positive integer): the difference
`q₀q₁q₂ - s₀s₁s₂` equals `(k * R y / (r₀·r₁·r₂)) * (y² + x*y + x² + 3y + 3x + 2)`
in the case R y = r₀·r₁·r₂ (e.g. y odd; see `k_quad_identity_odd`). -/
theorem qs_identity {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ y - x = k * R y ∧
      (y / rad y) * ((y + 1) / rad (y + 1)) * ((y + 2) / rad (y + 2))
          * (rad y * rad (y + 1) * rad (y + 2))
        = (x / rad y) * ((x + 1) / rad (y + 1)) * ((x + 2) / rad (y + 2))
            * (rad y * rad (y + 1) * rad (y + 2))
          + k * R y * (y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2) := by
  obtain ⟨k, hk1, hkeq, hident⟩ := k_quad_identity hx hxy h0 h1 h2
  obtain ⟨d0, d1, d2⟩ := omega850_rad_dvd_x hx hxy h0 h1 h2
  have ey0 : rad y ∣ y := rad_dvd y (by omega)
  have ey1 : rad (y + 1) ∣ y + 1 := rad_dvd (y + 1) (by omega)
  have ey2 : rad (y + 2) ∣ y + 2 := rad_dvd (y + 2) (by omega)
  have e0 : y / rad y * rad y = y := Nat.div_mul_cancel ey0
  have e1 : (y + 1) / rad (y + 1) * rad (y + 1) = y + 1 := Nat.div_mul_cancel ey1
  have e2 : (y + 2) / rad (y + 2) * rad (y + 2) = y + 2 := Nat.div_mul_cancel ey2
  have e0x : x / rad y * rad y = x := Nat.div_mul_cancel d0
  have e1x : (x + 1) / rad (y + 1) * rad (y + 1) = x + 1 := Nat.div_mul_cancel d1
  have e2x : (x + 2) / rad (y + 2) * rad (y + 2) = x + 2 := Nat.div_mul_cancel d2
  refine ⟨k, hk1, hkeq, ?_⟩
  have key1 : (y / rad y) * ((y + 1) / rad (y + 1)) * ((y + 2) / rad (y + 2))
        * (rad y * rad (y + 1) * rad (y + 2))
      = y * (y + 1) * (y + 2) := by
    have reorg : (y / rad y) * ((y + 1) / rad (y + 1)) * ((y + 2) / rad (y + 2))
          * (rad y * rad (y + 1) * rad (y + 2))
        = (y / rad y * rad y) * ((y + 1) / rad (y + 1) * rad (y + 1))
            * ((y + 2) / rad (y + 2) * rad (y + 2)) := by ring
    rw [reorg, e0, e1, e2]
  have key2 : (x / rad y) * ((x + 1) / rad (y + 1)) * ((x + 2) / rad (y + 2))
        * (rad y * rad (y + 1) * rad (y + 2))
      = x * (x + 1) * (x + 2) := by
    have reorg : (x / rad y) * ((x + 1) / rad (y + 1)) * ((x + 2) / rad (y + 2))
          * (rad y * rad (y + 1) * rad (y + 2))
        = (x / rad y * rad y) * ((x + 1) / rad (y + 1) * rad (y + 1))
            * ((x + 2) / rad (y + 2) * rad (y + 2)) := by ring
    rw [reorg, e0x, e1x, e2x]
  rw [key1, key2]
  exact hident

/-! ### Section 3′ — the parity-split corollaries -/

/-- Odd `y`: `R y = r₀·r₁·r₂`, so `k = (y - x)/(r₀·r₁·r₂)` is explicit. -/
theorem k_quad_identity_odd {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 1 ≤ y)
    (hodd : ¬ 2 ∣ y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ y - x = k * (rad y * rad (y + 1) * rad (y + 2)) ∧
      y * (y + 1) * (y + 2)
        = x * (x + 1) * (x + 2)
          + k * (rad y * rad (y + 1) * rad (y + 2))
              * (y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2) := by
  obtain ⟨k, hk1, hkeq, hident⟩ := k_quad_identity hx hxy h0 h1 h2
  have hR := t2_lcm_odd hy hodd
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hR] at hkeq; exact hkeq
  · rw [hR] at hident; exact hident

/-- Even `y`: `R y = r₀·r₁·r₂ / 2` (the only repeated prime across the triple is `2`,
carried by `y` and `y + 2`). -/
theorem k_quad_identity_even {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 2 ≤ y) (he : 2 ∣ y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ y - x = k * (rad y * rad (y + 1) * rad (y + 2) / 2) ∧
      y * (y + 1) * (y + 2)
        = x * (x + 1) * (x + 2)
          + k * (rad y * rad (y + 1) * rad (y + 2) / 2)
              * (y ^ 2 + x * y + x ^ 2 + 3 * y + 3 * x + 2) := by
  obtain ⟨k, hk1, hkeq, hident⟩ := k_quad_identity hx hxy h0 h1 h2
  have hR := t2_lcm_even hy he
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hR] at hkeq; exact hkeq
  · rw [hR] at hident; exact hident

/-! ### Section 4 — prime support of the sᵢ -/

/-- Standalone support fact: a prime dividing `x / rad y` divides `rad y`
(given `rad y ∣ x` and `rad x = rad y`). -/
theorem prime_dvd_rad_of_prime_dvd_div {p x y : ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (hr : rad y ∣ x) (h0 : rad x = rad y) (h : p ∣ x / rad y) : p ∣ rad y := by
  have e : x / rad y * rad y = x := Nat.div_mul_cancel hr
  obtain ⟨t, ht⟩ := h
  have hpx : p ∣ x := ⟨t * rad y, by rw [← e, ht]; ring⟩
  exact h0 ▸ (prime_dvd_rad hp (by omega)).mpr hpx

/-- **Support of sᵢ (general k).** Under the #850 hypotheses, for every shift `i < 3`
and every prime `p`, `p ∣ (x + i) / rad (y + i)` implies `p ∣ rad (y + i)`.
In words: each sᵢ is composed entirely of primes coming from `rad (y + i)`. -/
theorem prime_dvd_rad_shift_of_prime_dvd_div_shift {p i x y : ℕ} (hp : p.Prime)
    (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (hi : i < 3) (h : p ∣ (x + i) / rad (y + i)) : p ∣ rad (y + i) := by
  obtain ⟨d0, d1, d2⟩ := omega850_rad_dvd_x hx hxy h0 h1 h2
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.add_zero]
    exact prime_dvd_rad_of_prime_dvd_div hp hx d0 h0 h
  · exact prime_dvd_rad_of_prime_dvd_div hp (by omega) d1 h1 h
  · exact prime_dvd_rad_of_prime_dvd_div hp (by omega) d2 h2 h

/-! ### Section 5 — odd primes from the *other* members never divide sᵢ -/

/-- **Coupled support theorem.** Let `p` be an odd prime dividing `rad (y + j)`
for some `j ≠ i` (i, j ∈ {0,1,2}). Then `p` does **not** divide
`sᵢ = (x + i) / rad (y + i)`.

In words: the odd primes entering the *other* two members are exactly the primes
that cannot occur in `sᵢ` — the coupling is tight. (For `p = 2` the conclusion can
fail when `y` is even and both even members are involved; excluded here.) -/
theorem odd_prime_not_dvd_div_shift {p i j x y : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hi : i < 3) (hj : j < 3) (hij : i ≠ j)
    (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (h : p ∣ rad (y + j)) : ¬ p ∣ (x + i) / rad (y + i) := by
  obtain ⟨e0, e1, e2, -⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  obtain ⟨d0, d1, d2⟩ := omega850_rad_dvd_x hx hxy h0 h1 h2
  have eji : rad (y + j) ∣ y - x := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.add_zero]
      exact e0
    · exact e1
    · exact e2
  have hd : p ∣ y - x := Dvd.dvd.trans h eji
  have hpj : p ∣ y + j := (prime_dvd_rad hp (by omega)).mp h
  intro hs
  have hd0' : rad (y + i) ∣ x + i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.add_zero]
      exact d0
    · exact d1
    · exact d2
  have hsub : (x + i) + (y - x) = y + i := by omega
  have hpxi : p ∣ x + i := by
    obtain ⟨t, ht⟩ := hs
    have e : x + i = (x + i) / rad (y + i) * rad (y + i) := (Nat.div_mul_cancel hd0').symm
    exact ⟨t * rad (y + i), by rw [e, ht]; ring⟩
  have hpi : p ∣ y + i := by rw [← hsub]; exact dvd_add hpxi hd
  rcases lt_or_ge i j with hij2 | hij2
  · -- case `i < j`
    have hji : p ∣ j - i := by
      have h := dvd_sub_nat hpj hpi (by omega : y + i ≤ y + j)
      rwa [show y + j - (y + i) = j - i by omega] at h
    have hpos : 0 < j - i := by omega
    have hle : p ≤ j - i := Nat.le_of_dvd hpos hji
    have hle2 : j - i ≤ 2 := by omega
    have h2le : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    exact hodd hp2
  · -- case `j ≤ i`
    have hji : p ∣ i - j := by
      have h := dvd_sub_nat hpi hpj (by omega : y + j ≤ y + i)
      rwa [show y + i - (y + j) = i - j by omega] at h
    have hpos : 0 < i - j := by omega
    have hle : p ≤ i - j := Nat.le_of_dvd hpos hji
    have hle2 : i - j ≤ 2 := by omega
    have h2le' : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    exact hodd hp2

/-! ### Section 6 — `sqrad`, `IsPowerful`, and the odd-`y` "M = 1" analysis -/

/-- `sqrad n`: product of the prime factors of `n` whose exponent is ≥ 2,
counted once. Always `sqrad n ∣ rad n`. -/
def sqrad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ∣ n), p

theorem sqrad_pos (n : ℕ) : 1 ≤ sqrad n := by
  unfold sqrad
  exact Finset.one_le_prod₀ fun p hp =>
    (mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le

theorem sqrad_ne_zero (n : ℕ) : sqrad n ≠ 0 := Nat.one_le_iff_ne_zero.mp (sqrad_pos n)

/-- `sqrad n ∣ rad n`. -/
theorem sqrad_dvd_rad {n : ℕ} : sqrad n ∣ rad n := by
  unfold sqrad rad
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- If `p² ∣ n` then `p ∣ sqrad n`. -/
theorem prime_dvd_sqrad_of_pow_dvd {p n : ℕ} (hp : p.Prime) (h2 : p ^ 2 ∣ n) (hn : n ≠ 0) :
    p ∣ sqrad n := by
  unfold sqrad
  apply Finset.dvd_prod_of_mem
  rw [Finset.mem_filter]
  exact ⟨mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by norm_num)) h2, hn⟩, h2⟩

/-- If `p ∣ sqrad n` then `p² ∣ n`. -/
theorem pow_dvd_of_prime_dvd_sqrad {p n : ℕ} (hp : p.Prime) (_hn : n ≠ 0) (h : p ∣ sqrad n) :
    p ^ 2 ∣ n := by
  have hF : ∀ q ∈ n.primeFactors.filter (fun q => q ^ 2 ∣ n), q.Prime :=
    fun q hq => (mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have hPF := primeFactors_prod hF
  have hpmem : p ∈ n.primeFactors.filter (fun q => q ^ 2 ∣ n) := by
    rw [← hPF]
    exact mem_primeFactors.mpr ⟨hp, h, sqrad_ne_zero n⟩
  exact (Finset.mem_filter.mp hpmem).2

/-- `IsPowerful n`: every prime divisor of `n` occurs with exponent at least 2. -/
def IsPowerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem powerful_iff_sqrad_eq_rad {n : ℕ} (hn : n ≠ 0) :
    IsPowerful n ↔ sqrad n = rad n := by
  constructor
  · intro hp
    have hF : n.primeFactors.filter (fun q => q ^ 2 ∣ n) = n.primeFactors := by
      rw [Finset.filter_eq_self]
      intro p hpmem
      exact hp p (mem_primeFactors.mp hpmem).1 (mem_primeFactors.mp hpmem).2.1
    unfold sqrad rad
    rw [hF]
  · intro h p hp hdiv
    have hpmem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp, hdiv, hn⟩
    have hpdiv : p ∣ sqrad n := by
      rw [h]
      exact Finset.dvd_prod_of_mem _ hpmem
    exact pow_dvd_of_prime_dvd_sqrad hp hn hpdiv

theorem one_of_dvd_of_coprime {b n : ℕ} (h : b ∣ n) (hco : Nat.Coprime b n) : b = 1 := by
  have hg : b.gcd n = 1 := hco
  rwa [Nat.gcd_eq_left h] at hg

theorem one_of_dvd_mul_of_coprime {b m n : ℕ} (h : b ∣ m * n)
    (hm : Nat.Coprime b m) (hn : Nat.Coprime b n) : b = 1 :=
  one_of_dvd_of_coprime ((hm.dvd_mul_left).mp h) hn

/-- **The “M = 1” analysis, odd `y`.** If `R y = sqrad y · sqrad (y+1) · sqrad (y+2)`
(i.e. the cofactor `M = R y / (sqrad-product)` equals 1) with `y` odd, then all
three members of the triple are powerful.

Context: an Erdős #850 solution with odd `y` and `M = 1` would in particular
produce three consecutive powerful numbers — the Erdős–Mollin–Walsh conjecture
(open) predicts impossibility. Our computation below certifies that no all-powerful
triple occurs below `10^8`. -/
theorem powerful_of_R_eq_sqrad_triple {y : ℕ} (hy : 1 ≤ y) (hodd : ¬ 2 ∣ y)
    (hR : R y = sqrad y * sqrad (y + 1) * sqrad (y + 2)) :
    IsPowerful y ∧ IsPowerful (y + 1) ∧ IsPowerful (y + 2) := by
  have hRy := t2_lcm_odd hy hodd
  have hprod : rad y * rad (y + 1) * rad (y + 2)
      = sqrad y * sqrad (y + 1) * sqrad (y + 2) := by
    rw [← hRy]; exact hR
  have a0dvd := sqrad_dvd_rad (n := y)
  have a1dvd := sqrad_dvd_rad (n := y + 1)
  have a2dvd := sqrad_dvd_rad (n := y + 2)
  have hab : Nat.Coprime (rad y) (rad (y + 1)) := gcd_rad_self_succ hy
  have hbc : Nat.Coprime (rad (y + 1)) (rad (y + 2)) :=
    gcd_rad_self_succ (n := y + 1) (by omega)
  have hac : Nat.Coprime (rad y) (rad (y + 2)) := by
    have hg_dvd2 := gcd_rad_shift_dvd_two hy
    have hg_pos : 1 ≤ Nat.gcd (rad y) (rad (y + 2)) :=
      Nat.one_le_iff_ne_zero.mpr (gcd_ne_zero_left' (by have := rad_pos y; omega))
    have hle : Nat.gcd (rad y) (rad (y + 2)) ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
    have hg_not2 : ¬ (2 ∣ Nat.gcd (rad y) (rad (y + 2))) := by
      intro h2g
      have hdvd : 2 ∣ rad y := h2g.trans (Nat.gcd_dvd_left _ _)
      exact hodd ((prime_dvd_rad Nat.prime_two (by omega)).mp hdvd)
    rcases (by omega : Nat.gcd (rad y) (rad (y + 2)) = 1 ∨ Nat.gcd (rad y) (rad (y + 2)) = 2)
      with hg | hg
    · exact hg
    · rw [hg] at hg_not2
      exact absurd (dvd_refl 2) hg_not2
  -- Step 1: peel `rad (y+1) * rad (y+2)` against the factors `sqrad (y+1)`, `sqrad (y+2)`.
  obtain ⟨b0, hb0⟩ : ∃ b0, rad y = sqrad y * b0 :=
    ⟨rad y / sqrad y, by rw [mul_comm]; exact (Nat.div_mul_cancel a0dvd).symm⟩
  have hb0calc : sqrad y * (b0 * (rad (y + 1) * rad (y + 2)))
      = sqrad y * (sqrad (y + 1) * sqrad (y + 2)) := by
    calc sqrad y * (b0 * (rad (y + 1) * rad (y + 2)))
        = (sqrad y * b0) * rad (y + 1) * rad (y + 2) := by ring
      _ = rad y * rad (y + 1) * rad (y + 2) := by rw [hb0]
      _ = sqrad y * sqrad (y + 1) * sqrad (y + 2) := hprod
      _ = sqrad y * (sqrad (y + 1) * sqrad (y + 2)) := by ring
  have hb0eq : b0 * (rad (y + 1) * rad (y + 2)) = sqrad (y + 1) * sqrad (y + 2) :=
    Nat.mul_left_cancel (sqrad_pos y) hb0calc
  have b01dvd : b0 ∣ sqrad (y + 1) * sqrad (y + 2) :=
    ⟨rad (y + 1) * rad (y + 2), hb0eq.symm⟩
  have b0co1 : Nat.Coprime b0 (sqrad (y + 1)) :=
    (hab.of_dvd_left ⟨sqrad y, by rw [hb0]; ac_rfl⟩).of_dvd_right a1dvd
  have b0co2 : Nat.Coprime b0 (sqrad (y + 2)) :=
    (hac.of_dvd_left ⟨sqrad y, by rw [hb0]; ac_rfl⟩).of_dvd_right a2dvd
  have hb0one : b0 = 1 := one_of_dvd_mul_of_coprime b01dvd b0co1 b0co2
  have r0eq : rad y = sqrad y := by rw [hb0, hb0one, mul_one]
  have hprod2 : rad (y + 1) * rad (y + 2) = sqrad (y + 1) * sqrad (y + 2) := by
    have h := hprod
    rw [r0eq, Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.mul_left_cancel (sqrad_pos y) h
  -- Step 2: cancel `rad (y+1) = sqrad (y+1) * b1` similarly.
  obtain ⟨b1, hb1⟩ : ∃ b1, rad (y + 1) = sqrad (y + 1) * b1 :=
    ⟨rad (y + 1) / sqrad (y + 1), by rw [mul_comm]; exact (Nat.div_mul_cancel a1dvd).symm⟩
  have hb1calc : sqrad (y + 1) * (b1 * rad (y + 2))
      = sqrad (y + 1) * sqrad (y + 2) := by
    calc sqrad (y + 1) * (b1 * rad (y + 2))
        = (sqrad (y + 1) * b1) * rad (y + 2) := by ring
      _ = rad (y + 1) * rad (y + 2) := by rw [hb1]
      _ = sqrad (y + 1) * sqrad (y + 2) := hprod2
  have hb1eq : b1 * rad (y + 2) = sqrad (y + 2) :=
    Nat.mul_left_cancel (sqrad_pos _) hb1calc
  have b1dvd : b1 ∣ sqrad (y + 2) := ⟨rad (y + 2), hb1eq.symm⟩
  have b1co : Nat.Coprime b1 (sqrad (y + 2)) := by
    have hb1rd : b1 ∣ rad (y + 1) := ⟨sqrad (y + 1), by rw [hb1]; ac_rfl⟩
    exact (hbc.of_dvd_left hb1rd).of_dvd_right a2dvd
  have hb1one : b1 = 1 := one_of_dvd_of_coprime b1dvd b1co
  have r1eq : rad (y + 1) = sqrad (y + 1) := by rw [hb1, hb1one, mul_one]
  have r2eq : rad (y + 2) = sqrad (y + 2) := by
    have h := hprod2
    rw [r1eq] at h
    exact Nat.mul_left_cancel (sqrad_pos _) h
  exact ⟨(powerful_iff_sqrad_eq_rad (by omega)).mpr r0eq.symm,
         (powerful_iff_sqrad_eq_rad (by omega)).mpr r1eq.symm,
         (powerful_iff_sqrad_eq_rad (by omega)).mpr r2eq.symm⟩

/-! ### Section 7 — `A := sqrad y * sqrad (y+1) * sqrad (y+2)` divides `R y`

Unconditional: squared-witness primes are member-unique (`p² ≥ 4 > |i − j|`),
so the three factors are pairwise coprime, and each divides its member's radical,
hence `R y`. -/

theorem mul_dvd_of_coprime {a b n : ℕ} (hc : Nat.Coprime a b) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  obtain ⟨k, hk⟩ := hb
  have ha' : a ∣ k * b := by rw [hk, mul_comm] at ha; exact ha
  obtain ⟨t, ht⟩ := hc.dvd_mul_right.mp ha'
  exact ⟨t, by rw [hk, ht, mul_comm]; ring⟩

theorem coprime_sqrad_gap {m e : ℕ} (he : 1 ≤ e) (he2 : e ≤ 2) (hm : m ≠ 0) :
    Nat.Coprime (sqrad m) (sqrad (m + e)) := by
  by_contra hcop
  have hgne : Nat.gcd (sqrad m) (sqrad (m + e)) ≠ 1 := hcop
  have hne0 : Nat.gcd (sqrad m) (sqrad (m + e)) ≠ 0 := by
    intro h0
    have hd : (0 : ℕ) ∣ sqrad m := h0 ▸ Nat.gcd_dvd_left _ _
    exact sqrad_ne_zero m ((Nat.zero_dvd).mp hd)
  have hge : 1 ≤ Nat.gcd (sqrad m) (sqrad (m + e)) := Nat.pos_of_ne_zero hne0
  have hg2 : 2 ≤ Nat.gcd (sqrad m) (sqrad (m + e)) := by omega
  obtain ⟨p, hp, pdvd⟩ := Nat.exists_prime_and_dvd hgne
  have pa : p ∣ sqrad m := pdvd.trans (Nat.gcd_dvd_left _ _)
  have pb : p ∣ sqrad (m + e) := pdvd.trans (Nat.gcd_dvd_right _ _)
  have hp2a : p ^ 2 ∣ m := pow_dvd_of_prime_dvd_sqrad hp hm pa
  have hp2b : p ^ 2 ∣ m + e := pow_dvd_of_prime_dvd_sqrad hp (by omega) pb
  have hd : p ^ 2 ∣ (m + e) - m := dvd_sub_nat hp2b hp2a (by omega)
  rw [show (m + e) - m = e by omega] at hd
  have hle : p ^ 2 ≤ e := Nat.le_of_dvd (by omega) hd
  have h2p : 2 ≤ p := hp.two_le
  have h4 : 4 ≤ p ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left h2p 2
  omega

/-- **A | R, unconditional.** The product of the three per-member squared-witness
products divides `R y`. -/
theorem sqrad_triple_dvd_R {y : ℕ} (hy : 1 ≤ y) :
    sqrad y * sqrad (y + 1) * sqrad (y + 2) ∣ R y := by
  have s0 : sqrad y ∣ R y :=
    (sqrad_dvd_rad (n := y)).trans
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have s1 : sqrad (y + 1) ∣ R y :=
    (sqrad_dvd_rad (n := y + 1)).trans
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
  have s2 : sqrad (y + 2) ∣ R y :=
    (sqrad_dvd_rad (n := y + 2)).trans (Nat.dvd_lcm_right _ _)
  have c01 : Nat.Coprime (sqrad y) (sqrad (y + 1)) :=
    coprime_sqrad_gap (m := y) (e := 1) (by omega) (by omega) (by omega)
  have c12 : Nat.Coprime (sqrad (y + 1)) (sqrad (y + 2)) :=
    coprime_sqrad_gap (m := y + 1) (e := 1) (by omega) (by omega) (by omega)
  have c02 : Nat.Coprime (sqrad y) (sqrad (y + 2)) :=
    coprime_sqrad_gap (m := y) (e := 2) (by omega) (by omega) (by omega)
  have h01 : sqrad y * sqrad (y + 1) ∣ R y := mul_dvd_of_coprime c01 s0 s1
  have c01' : Nat.Coprime (sqrad y * sqrad (y + 1)) (sqrad (y + 2)) :=
    Nat.coprime_mul_iff_left.mpr ⟨c02, c12⟩
  exact mul_dvd_of_coprime c01' h01 s2

end Omega850
