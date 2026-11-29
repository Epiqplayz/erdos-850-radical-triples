/- Author: Nawaf Mujtaba (Project OMEGA-850) -/
/-
  Project OMEGA-850 — Round 2 (MISSION 8)
  Formalization of the Round 1 "Heavy-Element" / GCD-structure theorems.

  Everything here is proved unconditionally (no `sorry`, no axioms beyond the
  standard `[propext, Classical.choice, Quot.sound]`).  Theorems are stated for
  a hypothetical Erdős #850 pair `1 ≤ x < y` with the three rad-equalities
  `h0 h1 h2` at offsets `i = 0, 1, 2`.
-/
import Omega850.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

namespace Omega850

open Nat

/-! ### rad is positive, nonzero, squarefree -/

theorem rad_pos (n : ℕ) : 1 ≤ rad n := by
  unfold rad
  exact Finset.one_le_prod₀ fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem rad_ne_zero (n : ℕ) : rad n ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp (rad_pos n)

theorem rad_squarefree (n : ℕ) : Squarefree (rad n) :=
  squarefree_prod_primeFactors n

/-- For a prime `p`, `p ∣ rad n ↔ p ∈ n.primeFactors`. -/
theorem prime_dvd_rad_iff {p n : ℕ} (hp : p.Prime) : p ∣ rad n ↔ p ∈ n.primeFactors := by
  have h1 : p ∣ rad n ↔ p ∈ (rad n).primeFactors := by
    rw [mem_primeFactors]
    exact ⟨fun h => ⟨hp, h, rad_ne_zero n⟩, fun ⟨_, h, _⟩ => h⟩
  rwa [primeFactors_rad] at h1

/-- For a prime `p`, `p ∣ rad n ↔ p ∣ n` (via the mem_primeFactors characterization). -/
theorem prime_dvd_rad {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : p ∣ rad n ↔ p ∣ n := by
  rw [prime_dvd_rad_iff hp, mem_primeFactors]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨hp, h, hn⟩⟩

/-! ### The missing link from Round 1: `rad (a*b) = lcm (rad a) (rad b)` -/

theorem rad_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rad (a * b) = Nat.lcm (rad a) (rad b) := by
  have sq_lcm : Squarefree (Nat.lcm (rad a) (rad b)) := by
    rw [squarefree_iff_factorization_le_one
      (lcm_ne_zero (rad_ne_zero a) (rad_ne_zero b))]
    intro p
    rw [factorization_lcm (rad_ne_zero a) (rad_ne_zero b)]
    exact sup_le_iff.mpr ⟨(rad_squarefree a).natFactorization_le_one p,
      (rad_squarefree b).natFactorization_le_one p⟩
  exact (Squarefree.ext_iff (rad_squarefree _) sq_lcm).mpr fun p hp =>
    (prime_dvd_rad hp (mul_ne_zero ha hb)).trans <|
      (hp.dvd_mul).trans <|
        (or_congr (prime_dvd_rad hp ha).symm (prime_dvd_rad hp hb).symm).trans <|
          hp.dvd_lcm.symm

/-- **Round 1 missing link**: `R y = rad (y * (y+1) * (y+2))`. -/
theorem R_eq_rad_triple {y : ℕ} (hy : 1 ≤ y) :
    R y = rad (y * (y + 1) * (y + 2)) := by
  have hy1 : y ≠ 0 := by omega
  have hy2 : y + 1 ≠ 0 := Nat.succ_ne_zero _
  have hy3 : y + 2 ≠ 0 := Nat.succ_ne_zero _
  unfold R
  rw [← rad_mul hy1 hy2, ← rad_mul (mul_ne_zero hy1 hy2) hy3]

/-! ### GCD small lemmas: consecutive coprimality and `gcd ≤ 2` -/

theorem coprime_self_succ (n : ℕ) : Nat.Coprime n (n + 1) := by
  have hd : Nat.gcd n (n + 1) ∣ 1 := by
    have h := dvd_sub_nat (Nat.gcd_dvd_right n (n + 1)) (Nat.gcd_dvd_left n (n + 1))
      (Nat.le_add_right n 1)
    have h' : n + 1 - n = 1 := by omega
    rwa [h'] at h
  exact Nat.dvd_one.mp hd

theorem gcd_self_succ (n : ℕ) : Nat.gcd n (n + 1) = 1 :=
  (coprime_self_succ n).gcd_eq_one

theorem gcd_gcd_shift_dvd_two (y : ℕ) : Nat.gcd y (y + 2) ∣ 2 := by
  have h := dvd_sub_nat (Nat.gcd_dvd_right y (y + 2)) (Nat.gcd_dvd_left y (y + 2)) (Nat.le_add_right y 2)
  have h' : y + 2 - y = 2 := by omega
  rwa [h'] at h

/-! ### T4 (Heavy-Element Lemma): gᵢ := gcd (x+i) (y+i) ∣ d -/

theorem rad_dvd_gcd {x y i : ℕ} (_hx : 1 ≤ x) (hxy : x < y) (heq : rad (x + i) = rad (y + i)) :
    rad (y + i) ∣ Nat.gcd (x + i) (y + i) := by
  have hy : y + i ≠ 0 := by omega
  have hx' : x + i ≠ 0 := by omega
  have h1 : rad (y + i) ∣ (y + i) := rad_dvd _ hy
  have h2 : rad (y + i) ∣ (x + i) := by
    rw [← heq]; exact rad_dvd _ hx'
  exact dvd_gcd_iff.mpr ⟨h2, h1⟩

theorem gcd_dvd_d {x y i : ℕ} (_hx : 1 ≤ x) (hxy : x < y) :
    Nat.gcd (x + i) (y + i) ∣ y - x := by
  have h := dvd_sub_nat (Nat.gcd_dvd_right (x + i) (y + i)) (Nat.gcd_dvd_left (x + i) (y + i))
    (by omega : x + i ≤ y + i)
  rwa [Nat.add_sub_add_right] at h


/-! ### T4 (Heavy-Element Lemma): product bound and `2·G` bound -/

theorem gcd_ne_zero_left' {a b : ℕ} (ha : 0 < a) : Nat.gcd a b ≠ 0 := by
  rintro h
  have h0 := (Nat.gcd_eq_zero_iff).mp h
  exact Nat.ne_zero_of_lt ha h0.1

theorem t4_lcm_gcd_dvd_d {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2))
      ∣ y - x := by
  exact lcm_dvd_iff.mpr
    ⟨lcm_dvd_iff.mpr ⟨gcd_dvd_d hx hxy (i := 0), gcd_dvd_d hx hxy (i := 1)⟩,
     gcd_dvd_d hx hxy (i := 2)⟩

/-- The three gcds of a #850 hypothetical are pairwise almost coprime; the 2-part is at most 2. -/
theorem t4_gcd_mul_le_two_mul_lcm {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    Nat.gcd x y * Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 2) (y + 2)
      ≤ 2 * Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2)) := by
  set g0 := Nat.gcd x y with hg0
  set g1 := Nat.gcd (x + 1) (y + 1) with hg1
  set g2 := Nat.gcd (x + 2) (y + 2) with hg2
  have hy : 1 ≤ y := by omega
  -- g0, g1 coprime: any common divisor divides y and y+1
  have hg01 : Nat.Coprime g0 g1 := by
    have hd : Nat.gcd g0 g1 ∣ 1 := by
      have hy1 : Nat.gcd y (y + 1) = 1 := gcd_self_succ y
      have h1 : Nat.gcd g0 g1 ∣ y :=
        (Nat.gcd_dvd_left g0 g1).trans (Nat.gcd_dvd_right x y)
      have h2 : Nat.gcd g0 g1 ∣ y + 1 :=
        (Nat.gcd_dvd_right g0 g1).trans (Nat.gcd_dvd_right (x + 1) (y + 1))
      rw [← hy1]
      exact dvd_gcd_iff.mpr ⟨h1, h2⟩
    exact Nat.dvd_one.mp hd
  -- g1, g2 coprime: any common divisor divides y+1 and y+2
  have hg12 : Nat.Coprime g1 g2 := by
    have hy2 : Nat.gcd (y + 1) (y + 2) = 1 := by
      rw [show y + 2 = (y + 1) + 1 by omega]
      exact gcd_self_succ (y + 1)
    have h1 : Nat.gcd g1 g2 ∣ y + 1 :=
      (Nat.gcd_dvd_left g1 g2).trans (Nat.gcd_dvd_right (x + 1) (y + 1))
    have h2 : Nat.gcd g1 g2 ∣ y + 2 :=
      (Nat.gcd_dvd_right g1 g2).trans (Nat.gcd_dvd_right (x + 2) (y + 2))
    have hd : Nat.gcd g1 g2 ∣ 1 := by
      rw [← hy2]
      exact dvd_gcd_iff.mpr ⟨h1, h2⟩
    exact Nat.dvd_one.mp hd
  -- lcm g0 g1 = g0 * g1
  have hlcm01 : Nat.lcm g0 g1 = g0 * g1 := Nat.Coprime.lcm_eq_mul hg01
  -- m := gcd (g0*g1) g2 divides 2
  have hm : Nat.gcd (g0 * g1) g2 ∣ 2 := by
    have hmco : Nat.Coprime (Nat.gcd (g0 * g1) g2) g1 := by
      have hd2 : Nat.gcd (Nat.gcd (g0 * g1) g2) g1 ∣ 1 := by
        have hy2 : Nat.gcd (y + 1) (y + 2) = 1 := by
          rw [show y + 2 = (y + 1) + 1 by omega]
          exact gcd_self_succ (y + 1)
        have h1 : Nat.gcd (Nat.gcd (g0 * g1) g2) g1 ∣ g1 := Nat.gcd_dvd_right _ _
        have h3 : Nat.gcd (Nat.gcd (g0 * g1) g2) g1 ∣ g2 :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        have h1' : Nat.gcd (Nat.gcd (g0 * g1) g2) g1 ∣ y + 1 :=
          h1.trans (Nat.gcd_dvd_right (x + 1) (y + 1))
        have h2' : Nat.gcd (Nat.gcd (g0 * g1) g2) g1 ∣ y + 2 :=
          h3.trans (Nat.gcd_dvd_right (x + 2) (y + 2))
        rw [← hy2]
        exact dvd_gcd_iff.mpr ⟨h1', h2'⟩
      exact Nat.dvd_one.mp hd2
    have hm_dvd_g0 : Nat.gcd (g0 * g1) g2 ∣ g0 := by
      have h := Nat.gcd_dvd_left (g0 * g1) g2
      exact (hmco.dvd_mul_right).mp h
    have hm1 : Nat.gcd (g0 * g1) g2 ∣ y := hm_dvd_g0.trans (Nat.gcd_dvd_right x y)
    have hm2 : Nat.gcd (g0 * g1) g2 ∣ y + 2 :=
      (Nat.gcd_dvd_right (g0 * g1) g2).trans (Nat.gcd_dvd_right (x + 2) (y + 2))
    have h := dvd_sub_nat hm2 hm1 (Nat.le_add_right y 2)
    have h2 : y + 2 - y = 2 := by omega
    rwa [h2] at h
  have hm_le : Nat.gcd (g0 * g1) g2 ≤ 2 := Nat.le_of_dvd (by decide) hm
  -- assemble
  rw [hlcm01]
  have hgm := Nat.gcd_mul_lcm (g0 * g1) g2
  -- hgm : gcd (g0*g1) g2 * lcm (g0*g1) g2 = (g0*g1) * g2
  have h3 : g0 * g1 * g2 = Nat.gcd (g0 * g1) g2 * Nat.lcm (g0 * g1) g2 := by
    exact hgm.symm
  rw [h3]
  exact Nat.mul_le_mul hm_le (Nat.le_refl _)


/-! ### T4 (Heavy-Element Lemma), continued: `rᵢ ≤ gᵢ` and the product bound -/

theorem t4_heavy_element {x y i : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (heq : rad (x + i) = rad (y + i)) :
    rad (y + i) ≤ Nat.gcd (x + i) (y + i) := by
  have hpos : 0 < Nat.gcd (x + i) (y + i) := by
    rcases Nat.eq_zero_or_pos (Nat.gcd (x + i) (y + i)) with h0 | hpos
    · exfalso
      have := (Nat.gcd_eq_zero_iff).mp h0
      omega
    · exact hpos
  exact Nat.le_of_dvd hpos (rad_dvd_gcd hx hxy heq)

theorem rad_pos_shift (y i : ℕ) : 1 ≤ rad (y + i) := rad_pos _

/-- **T4 (full form)**: `rad y * rad (y+1) * rad (y+2) ≤ g₀g₁g₂ ≤ 2G ≤ 2d < 2y`. -/
theorem t4_product_rad_le_two_mul_d {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    rad y * rad (y + 1) * rad (y + 2) ≤ 2 * (y - x) := by
  have e0 := t4_heavy_element (i := 0) hx hxy h0
  have e1 := t4_heavy_element (i := 1) hx hxy h1
  have e2 := t4_heavy_element (i := 2) hx hxy h2
  have p01 := Nat.mul_le_mul e0 e1
  have p012 := Nat.mul_le_mul p01 e2
  have hG := t4_gcd_mul_le_two_mul_lcm hx hxy
  have hLd : Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2))
      ∣ y - x := t4_lcm_gcd_dvd_d hx hxy
  have hg2pos : 0 < Nat.gcd (x + 2) (y + 2) := by
    rcases Nat.eq_zero_or_pos (Nat.gcd (x + 2) (y + 2)) with h0 | hpos
    · exfalso; have := (Nat.gcd_eq_zero_iff).mp h0; omega
    · exact hpos
  have hGpos : 0 < Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2)) := by
    have hne : Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1)) ≠ 0 := by
      apply lcm_ne_zero (gcd_ne_zero_left' (by omega : 0 < x)) (gcd_ne_zero_left' (by omega : 0 < x + 1))
    exact Nat.pos_of_ne_zero (lcm_ne_zero hne (Nat.ne_of_gt hg2pos))
  have hGd : Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2)) ≤ y - x :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hLd
  calc rad y * rad (y + 1) * rad (y + 2) ≤ Nat.gcd x y * Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 2) (y + 2) := p012
    _ ≤ 2 * Nat.lcm (Nat.lcm (Nat.gcd x y) (Nat.gcd (x + 1) (y + 1))) (Nat.gcd (x + 2) (y + 2)) := hG
    _ ≤ 2 * (y - x) := Nat.mul_le_mul_left 2 hGd

/-! ### `R y` is nonzero and squarefree; valuation helpers -/

theorem R_ne_zero (y : ℕ) : R y ≠ 0 := by
  show Nat.lcm (Nat.lcm (rad y) (rad (y + 1))) (rad (y + 2)) ≠ 0
  exact lcm_ne_zero
    (lcm_ne_zero (rad_ne_zero y) (rad_ne_zero _)) (rad_ne_zero _)

theorem squarefree_R (y : ℕ) : Squarefree (R y) := by
  show Squarefree (Nat.lcm (Nat.lcm (rad y) (rad (y + 1))) (rad (y + 2)))
  have hn : Nat.lcm (Nat.lcm (rad y) (rad (y + 1))) (rad (y + 2)) ≠ 0 :=
    lcm_ne_zero (lcm_ne_zero (rad_ne_zero y) (rad_ne_zero _)) (rad_ne_zero _)
  rw [squarefree_iff_factorization_le_one hn]
  intro p
  rw [factorization_lcm (lcm_ne_zero (rad_ne_zero y) (rad_ne_zero _)) (rad_ne_zero _),
    factorization_lcm (rad_ne_zero y) (rad_ne_zero _)]
  exact sup_le_iff.mpr
    ⟨sup_le_iff.mpr ⟨(rad_squarefree y).natFactorization_le_one p,
      (rad_squarefree _).natFactorization_le_one p⟩,
     (rad_squarefree _).natFactorization_le_one p⟩

theorem factorization_gcd_min {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [factorization_gcd ha hb, Finsupp.inf_apply]

/-- `vₚ(d) ≥ min(vₚ(x+i), vₚ(y+i))` — the gcd divides `d`. -/
theorem t7_factorization_d_ge {x y i : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 1 ≤ y) (p : ℕ) :
    min ((x + i).factorization p) ((y + i).factorization p) ≤ (y - x).factorization p := by
  have hg := gcd_dvd_d (x := x) (y := y) (i := i) hx hxy
  have hgne : Nat.gcd (x + i) (y + i) ≠ 0 := gcd_ne_zero_left' (by omega)
  have hdne : y - x ≠ 0 := Nat.sub_ne_zero_of_lt hxy
  have h := (Nat.factorization_le_iff_dvd hgne hdne).mpr hg
  have h' := (Finsupp.le_def.mp h) p
  rwa [factorization_gcd_min (by omega) (by omega)] at h'

/-- `p ∣ y+i ⟹ p ∣ R y`. -/
theorem prime_dvd_R_of_dvd_shift {p y i : ℕ} (hp : p.Prime) (hy : 1 ≤ y) (hpi : p ∣ y + i)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) : p ∣ R y := by
  have hpi' : p ∣ rad (y + i) := (prime_dvd_rad hp (by omega)).mpr hpi
  unfold R
  rcases hi with rfl | rfl | rfl
  · exact dvd_lcm_of_dvd_left (dvd_lcm_of_dvd_left hpi' _) _
  · exact dvd_lcm_of_dvd_left (dvd_lcm_of_dvd_right hpi' _) _
  · exact dvd_lcm_of_dvd_right hpi' _

/-- `p` prime, `p ∣ y+i`, `i ≤ 2` ⟹ `vₚ(R y) = 1`. -/
theorem factorization_R_eq_one_of_prime_dvd_shift {p y i : ℕ} (hp : p.Prime) (hy : 1 ≤ y)
    (hpi : p ∣ y + i) (hi : i ≤ 2) : (R y).factorization p = 1 := by
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hpR : p ∣ R y := prime_dvd_R_of_dvd_shift hp hy hpi hi3
  exact Nat.factorization_eq_one_of_squarefree (squarefree_R y) hp hpR


/-! ### T7 (valuation criterion on `k = (y−x)/R(y)`) -/

theorem t7_one {x y i : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 1 ≤ y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (hi : i ≤ 2) {p : ℕ} (hp : p.Prime) (hpi : p ∣ y + i) :
    p ^ (min ((x + i).factorization p) ((y + i).factorization p) - 1) ∣ (y - x) / R y := by
  have hRD : R y ∣ y - x := (omega850_radical_reduction hx hxy h0 h1 h2).2.2.2
  have hdpos : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hRle : R y ≤ y - x := Nat.le_of_dvd hdpos hRD
  have hkpos : 0 < (y - x) / R y := Nat.div_pos hRle (Nat.pos_of_ne_zero (R_ne_zero y))
  have hkne : (y - x) / R y ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
  have hmul : (y - x) / R y * R y = y - x := Nat.div_mul_cancel hRD
  have hfeq : (y - x).factorization p = (R y).factorization p + ((y - x) / R y).factorization p := by
    have h : ((y - x) / R y * R y).factorization =
        ((y - x) / R y).factorization + (R y).factorization :=
      Nat.factorization_mul hkne (R_ne_zero y)
    rw [hmul] at h
    have h' := congr_arg (fun f : ℕ →₀ ℕ => f p) h
    simp only [Finsupp.add_apply] at h'
    omega
  have hR1 : (R y).factorization p = 1 := factorization_R_eq_one_of_prime_dvd_shift hp hy hpi hi
  have hmin := t7_factorization_d_ge (x := x) (y := y) (i := i) hx hxy hy p
  have hk_ge : min ((x + i).factorization p) ((y + i).factorization p) - 1
      ≤ ((y - x) / R y).factorization p := by
    rw [hR1] at hfeq
    omega
  exact (hp.pow_dvd_iff_le_factorization hkne).mpr hk_ge

theorem t7_two {x y i : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 1 ≤ y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (hi : i ≤ 2) {p : ℕ} (hp : p.Prime) (hpi : p ∣ y + i)
    (hpk : ¬ p ∣ (y - x) / R y) :
    min ((x + i).factorization p) ((y + i).factorization p) = 1 := by
  have heq : rad (x + i) = rad (y + i) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hprad : p ∣ rad (y + i) := (prime_dvd_rad hp (by omega)).mpr hpi
  have hprad' : p ∣ rad (x + i) := by rwa [← heq] at hprad
  have hpx : p ∣ x + i := (prime_dvd_rad hp (by omega)).mp hprad'
  have hf1 : 1 ≤ (y + i).factorization p :=
    (hp.dvd_iff_one_le_factorization (by omega)).mp hpi
  have hf2 : 1 ≤ (x + i).factorization p :=
    (hp.dvd_iff_one_le_factorization (by omega)).mp hpx
  have hmin1 : 1 ≤ min ((x + i).factorization p) ((y + i).factorization p) := by omega
  by_contra hne
  have hmin2 : 2 ≤ min ((x + i).factorization p) ((y + i).factorization p) := by omega
  have hdvd := t7_one hx hxy hy h0 h1 h2 hi hp hpi
  have hge : 1 ≤ min ((x + i).factorization p) ((y + i).factorization p) - 1 := by omega
  have hpk_dvd : p ^ 1 ∣ (y - x) / R y := (pow_dvd_pow p hge).trans hdvd
  rw [pow_one] at hpk_dvd
  exact hpk hpk_dvd

theorem t7_four {x y i : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : 1 ≤ y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (hi : i ≤ 2) (hk : (y - x) / R y = 1) :
    Nat.gcd (x + i) (y + i) = rad (y + i) := by
  have heq : rad (x + i) = rad (y + i) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hRD : R y ∣ y - x := (omega850_radical_reduction hx hxy h0 h1 h2).2.2.2
  have hdpos : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hd_eq : y - x = R y := by
    have h' := Nat.div_mul_cancel hRD
    rw [hk, Nat.one_mul] at h'
    exact h'.symm
  have hg_dvd_d : Nat.gcd (x + i) (y + i) ∣ y - x := gcd_dvd_d hx hxy
  have hg_dvd_R : Nat.gcd (x + i) (y + i) ∣ R y := by rwa [← hd_eq]
  have hgne : Nat.gcd (x + i) (y + i) ≠ 0 := gcd_ne_zero_left' (by omega)
  have hg_sq : Squarefree (Nat.gcd (x + i) (y + i)) := by
    rw [squarefree_iff_factorization_le_one hgne]
    intro p
    have hle := (Finsupp.le_def.mp
      (Nat.factorization_le_iff_dvd hgne (R_ne_zero y) |>.mpr hg_dvd_R)) p
    exact le_trans hle ((squarefree_R y).natFactorization_le_one p)
  have hpp : (Nat.gcd (x + i) (y + i)).primeFactors = (y + i).primeFactors := by
    apply Finset.Subset.antisymm
    · intro p hpf
      have hd := (mem_primeFactors.mp hpf).2.1
      exact mem_primeFactors.mpr
        ⟨(mem_primeFactors.mp hpf).1, hd.trans (Nat.gcd_dvd_right (x + i) (y + i)), by omega⟩
    · intro p hpf
      have hp := (mem_primeFactors.mp hpf).1
      have hyp : p ∣ y + i := (mem_primeFactors.mp hpf).2.1
      have hpi' : p ∣ rad (y + i) := (prime_dvd_rad hp (by omega)).mpr hyp
      have hg2 : p ∣ Nat.gcd (x + i) (y + i) :=
        dvd_trans hpi' (rad_dvd_gcd hx hxy heq)
      exact mem_primeFactors.mpr ⟨hp, hg2, hgne⟩
  rw [rad, ← prod_primeFactors_of_squarefree hg_sq, hpp]


/-! ### Section 3 — T4 (exponent transfer) -/

theorem t4_min_pow_dvd {x y i p : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hxy : x < y) :
    p ^ min ((y + i).factorization p) ((y - x).factorization p) ∣ x + i := by
  have hyi : y + i ≠ 0 := by omega
  have hd : y - x ≠ 0 := by omega
  have hpow_yi : p ^ min ((y + i).factorization p) ((y - x).factorization p) ∣ y + i := by
    exact (hp.pow_dvd_iff_le_factorization hyi).mpr
      (min_le_left _ _)
  have hpow_d : p ^ min ((y + i).factorization p) ((y - x).factorization p) ∣ y - x := by
    exact (hp.pow_dvd_iff_le_factorization hd).mpr
      (min_le_right _ _)
  have hsub : x + i = (y + i) - (y - x) := by omega
  rw [hsub]
  exact dvd_sub_nat hpow_yi hpow_d (by omega)

theorem t4_min_le {x y i p : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hxy : x < y) :
    min ((y + i).factorization p) ((y - x).factorization p) ≤ (x + i).factorization p := by
  have hxd : x + i ≠ 0 := by omega
  exact (hp.pow_dvd_iff_le_factorization hxd).mp (t4_min_pow_dvd hp hx hxy)

theorem t4_exponent_transfer {x y i p : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hxy : x < y)
    (hne : (y + i).factorization p ≠ (y - x).factorization p) :
    (x + i).factorization p = min ((y + i).factorization p) ((y - x).factorization p) := by
  have hyi : y + i ≠ 0 := by omega
  have hxd : x + i ≠ 0 := by omega
  have hd : y - x ≠ 0 := by omega
  have hge := t4_min_le (i := i) hp hx hxy
  rcases Nat.lt_or_ge ((y + i).factorization p) ((y - x).factorization p) with hab | hba
  · have hmin : min ((y + i).factorization p) ((y - x).factorization p)
        = (y + i).factorization p := min_eq_left hab.le
    rw [hmin] at hge
    by_contra hcon
    have hxige : (y + i).factorization p + 1 ≤ (x + i).factorization p := by omega
    have hdvd_x : p ^ ((y + i).factorization p + 1) ∣ x + i :=
      (hp.pow_dvd_iff_le_factorization hxd).mpr hxige
    have hdvd_d : p ^ ((y + i).factorization p + 1) ∣ y - x :=
      (hp.pow_dvd_iff_le_factorization hd).mpr (by omega)
    have hdvd_yi : p ^ ((y + i).factorization p + 1) ∣ y + i := by
      have hye : y + i = (x + i) + (y - x) := by omega
      conv_rhs => rw [hye]
      exact dvd_add hdvd_x hdvd_d
    have hfar := (hp.pow_dvd_iff_le_factorization hyi).mp hdvd_yi
    omega
  · have hab' : (y - x).factorization p < (y + i).factorization p := by
      rcases Nat.lt_or_ge ((y - x).factorization p) ((y + i).factorization p) with h | h
      · exact h
      · exact absurd (le_antisymm hba h).symm hne
    have hmin : min ((y + i).factorization p) ((y - x).factorization p)
        = (y - x).factorization p := min_eq_right hab'.le
    rw [hmin] at hge
    by_contra hcon
    have hxige : (y - x).factorization p + 1 ≤ (x + i).factorization p := by omega
    have hdvd_x : p ^ ((y - x).factorization p + 1) ∣ x + i :=
      (hp.pow_dvd_iff_le_factorization hxd).mpr hxige
    have hdvd_yi : p ^ ((y - x).factorization p + 1) ∣ y + i :=
      (hp.pow_dvd_iff_le_factorization hyi).mpr (by omega)
    have hdvd_d : p ^ ((y - x).factorization p + 1) ∣ y - x := by
      have hde : y - x = (y + i) - (x + i) := by omega
      conv_rhs => rw [hde]
      exact dvd_sub_nat hdvd_yi hdvd_x (by omega)
    have hfar := (hp.pow_dvd_iff_le_factorization hd).mp hdvd_d
    omega

theorem t4_exponent_eq_case {x y i p : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hxy : x < y)
    (heq : (y + i).factorization p = (y - x).factorization p) :
    (y - x).factorization p ≤ (x + i).factorization p := by
  have hge := t4_min_le (i := i) hp hx hxy
  rwa [heq, min_eq_left (le_refl _)] at hge

/-! ### Section 4 — support lemmas, Theorem 2 (lcm factorization), T9 (constant bounds) -/

theorem rad_eq_of_primeFactors_eq {a b : ℕ} (h : a.primeFactors = b.primeFactors) :
    rad a = rad b := by
  unfold rad
  rw [h]

theorem gcd_dvd_gcd_of_dvd {a b c d : ℕ} (hac : a ∣ c) (hbd : b ∣ d) :
    Nat.gcd a b ∣ Nat.gcd c d :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans hac) ((Nat.gcd_dvd_right a b).trans hbd)

theorem gcd_rad_self_succ {n : ℕ} (hn : 1 ≤ n) : Nat.gcd (rad n) (rad (n + 1)) = 1 := by
  have h := gcd_dvd_gcd_of_dvd (rad_dvd n (by omega)) (rad_dvd (n + 1) (by omega))
  rwa [gcd_self_succ n, Nat.dvd_one] at h

theorem gcd_rad_shift_dvd_two {y : ℕ} (hy : 1 ≤ y) : Nat.gcd (rad y) (rad (y + 2)) ∣ 2 :=
  (gcd_dvd_gcd_of_dvd (rad_dvd y (by omega)) (rad_dvd (y + 2) (by omega))).trans
    (gcd_gcd_shift_dvd_two y)

theorem gcd_mul_eq_gcd_of_coprime {a b c : ℕ} (h : Nat.Coprime b c) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  apply Nat.dvd_antisymm
  · have hg_dvd_c : Nat.gcd (a * b) c ∣ c := Nat.gcd_dvd_right _ _
    have hg_dvd_ab : Nat.gcd (a * b) c ∣ a * b := Nat.gcd_dvd_left _ _
    have hco : Nat.Coprime (Nat.gcd (a * b) c) b := h.symm.coprime_dvd_left hg_dvd_c
    have hga : Nat.gcd (a * b) c ∣ a := hco.dvd_mul_right.mp hg_dvd_ab
    exact Nat.dvd_gcd hga hg_dvd_c
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_left a c).trans (Nat.dvd_mul_right a b))
      (Nat.gcd_dvd_right a c)

theorem two_le_rad_of_even_dvd {n : ℕ} (h2 : 2 ∣ n) (hn : 0 < n) : 2 ≤ rad n := by
  have hn0 : n ≠ 0 := by omega
  exact Nat.le_of_dvd (rad_pos n) ((prime_dvd_rad Nat.prime_two hn0).mpr h2)

theorem three_le_rad_of_not_two_dvd {n : ℕ} (hn3 : 3 ≤ n) (h2 : ¬ 2 ∣ n) : 3 ≤ rad n := by
  have hn1 : n ≠ 1 := by omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpne2 : p ≠ 2 := by rintro rfl; exact h2 hpd
    omega
  exact le_trans hp3 (Nat.le_of_dvd (rad_pos n) ((prime_dvd_rad hp (by omega)).mpr hpd))

theorem t2_lcm_odd {y : ℕ} (hy : 1 ≤ y) (hodd : ¬ 2 ∣ y) :
    R y = rad y * rad (y + 1) * rad (y + 2) := by
  have hab : Nat.Coprime (rad y) (rad (y + 1)) := gcd_rad_self_succ hy
  have hbc : Nat.Coprime (rad (y + 1)) (rad (y + 2)) := gcd_rad_self_succ (n := y + 1) (by omega)
  have hg_dvd2 := gcd_rad_shift_dvd_two hy
  have hac : Nat.Coprime (rad y) (rad (y + 2)) := by
    have hg_pos : 1 ≤ Nat.gcd (rad y) (rad (y + 2)) :=
      Nat.one_le_iff_ne_zero.mpr (gcd_ne_zero_left' (by have := rad_pos y; omega))
    have hle : Nat.gcd (rad y) (rad (y + 2)) ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
    have hg2 : ¬ (2 ∣ Nat.gcd (rad y) (rad (y + 2))) := by
      intro h2g
      have hdvd : 2 ∣ rad y := h2g.trans (Nat.gcd_dvd_left _ _)
      exact hodd ((prime_dvd_rad Nat.prime_two (by omega)).mp hdvd)
    have hg_eq : Nat.gcd (rad y) (rad (y + 2)) = 1 := by
      rcases (by omega : Nat.gcd (rad y) (rad (y + 2)) = 1 ∨ Nat.gcd (rad y) (rad (y + 2)) = 2)
        with h | h
      · exact h
      · rw [h] at hg2
        exact absurd (dvd_refl 2) hg2
    exact hg_eq
  have hlcm1 : Nat.lcm (rad y) (rad (y + 1)) = rad y * rad (y + 1) :=
    Nat.Coprime.lcm_eq_mul hab
  have hcop2 : Nat.Coprime (rad y * rad (y + 1)) (rad (y + 2)) := Nat.Coprime.mul_left hac hbc
  have hlcm2 : Nat.lcm (rad y * rad (y + 1)) (rad (y + 2))
      = rad y * rad (y + 1) * rad (y + 2) := Nat.Coprime.lcm_eq_mul hcop2
  unfold R
  rw [hlcm1, hlcm2]

theorem t2_lcm_even {y : ℕ} (hy : 2 ≤ y) (he : 2 ∣ y) :
    R y = rad y * rad (y + 1) * rad (y + 2) / 2 := by
  have hab : Nat.Coprime (rad y) (rad (y + 1)) := gcd_rad_self_succ (by omega)
  have hbc : Nat.Coprime (rad (y + 1)) (rad (y + 2)) := gcd_rad_self_succ (n := y + 1) (by omega)
  have hg2 : Nat.gcd (rad y) (rad (y + 2)) = 2 := by
    have hd2 := gcd_rad_shift_dvd_two (y := y) (by omega)
    have h2a : 2 ∣ rad y := (prime_dvd_rad Nat.prime_two (by omega)).mpr he
    have h2c : 2 ∣ rad (y + 2) := (prime_dvd_rad Nat.prime_two (by omega)).mpr
      (dvd_add he (dvd_refl 2))
    have hg_dvd : 2 ∣ Nat.gcd (rad y) (rad (y + 2)) := Nat.dvd_gcd h2a h2c
    have hle : Nat.gcd (rad y) (rad (y + 2)) ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    have hge : 2 ≤ Nat.gcd (rad y) (rad (y + 2)) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (gcd_ne_zero_left' (by have := rad_pos y; omega))) hg_dvd
    omega
  have hlcm1 : Nat.lcm (rad y) (rad (y + 1)) = rad y * rad (y + 1) :=
    Nat.Coprime.lcm_eq_mul hab
  have hg_mul : Nat.gcd (rad y * rad (y + 1)) (rad (y + 2)) = 2 := by
    rw [gcd_mul_eq_gcd_of_coprime hbc, hg2]
  have hlcm : Nat.lcm (rad y * rad (y + 1)) (rad (y + 2))
      = rad y * rad (y + 1) * rad (y + 2) / 2 := by
    have h := Nat.gcd_mul_lcm (rad y * rad (y + 1)) (rad (y + 2))
    rw [hg_mul] at h
    have hX : (rad y * rad (y + 1)) * rad (y + 2)
        = 2 * Nat.lcm (rad y * rad (y + 1)) (rad (y + 2)) := h.symm
    rw [hX, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  unfold R
  rw [hlcm1, hlcm]

theorem t9_odd_bound {y : ℕ} (hy : 3 ≤ y) (hodd : ¬ 2 ∣ y) : 18 ≤ R y := by
  have hodd2 : ¬ 2 ∣ y + 2 := by
    intro h
    have hd := Nat.dvd_sub h (dvd_refl 2)
    have hyeq : y + 2 - 2 = y := by omega
    rw [hyeq] at hd
    exact hodd hd
  have h2y1 : 2 ∣ y + 1 := by
    rcases Nat.even_or_odd y with he | ho
    · obtain ⟨r, rfl⟩ := he
      exact absurd (⟨r, by omega⟩ : (2 : ℕ) ∣ r + r) hodd
    · obtain ⟨k, hk⟩ := ho
      exact ⟨k + 1, by omega⟩
  rw [t2_lcm_odd (by omega : 1 ≤ y) hodd]
  have ha := three_le_rad_of_not_two_dvd (n := y) hy hodd
  have hb := two_le_rad_of_even_dvd (n := y + 1) h2y1 (by omega)
  have hc := three_le_rad_of_not_two_dvd (n := y + 2) (by omega) hodd2
  have h1 : 3 * 2 ≤ rad y * rad (y + 1) := Nat.mul_le_mul ha hb
  have h2 := Nat.mul_le_mul h1 hc
  have h3 : (3 : ℕ) * 2 * 3 ≤ rad y * rad (y + 1) * rad (y + 2) := h2
  omega

theorem t9_even_bound {y : ℕ} (hy : 2 ≤ y) (he : 2 ∣ y) : 6 ≤ R y := by
  have h2y1 : ¬ 2 ∣ (y + 1) := by
    intro h
    have hd := Nat.dvd_sub h he
    have hyx : y + 1 - y = 1 := by omega
    rw [hyx] at hd
    norm_num at hd
  have h2y2 : 2 ∣ (y + 2) := dvd_add he (dvd_refl 2)
  have hb3 := three_le_rad_of_not_two_dvd (n := y + 1) (by omega) h2y1
  rw [t2_lcm_even hy he]
  have ha := two_le_rad_of_even_dvd (n := y) he (by omega)
  have hc := two_le_rad_of_even_dvd (n := y + 2) h2y2 (by omega)
  have h1 : 2 * 3 ≤ rad y * rad (y + 1) := Nat.mul_le_mul ha hb3
  have h2 := Nat.mul_le_mul h1 hc
  have h3 : (2 : ℕ) * 3 * 2 ≤ rad y * rad (y + 1) * rad (y + 2) := h2
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  omega

/-! ### Section 5 — T5 (support ray) -/

theorem t5_rad_eq_of_dvd_pow {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : ∃ N : ℕ, u ∣ v ^ N ∧ v ∣ u ^ N) : rad u = rad v := by
  obtain ⟨N, hN⟩ := h
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  apply rad_eq_of_primeFactors_eq
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨hpp, hpdvd, _⟩ := mem_primeFactors.mp hp
    have hpv : p ∣ v := hpp.dvd_of_dvd_pow (dvd_trans hpdvd hN.1)
    exact mem_primeFactors.mpr ⟨hpp, hpv, hv0⟩
  · intro p hp
    obtain ⟨hpp, hpdvd, _⟩ := mem_primeFactors.mp hp
    have hpu : p ∣ u := hpp.dvd_of_dvd_pow (dvd_trans hpdvd hN.2)
    exact mem_primeFactors.mpr ⟨hpp, hpu, hu0⟩

theorem t5_dvd_pow_of_rad_eq {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (h : rad u = rad v) :
    ∃ N : ℕ, u ∣ v ^ N ∧ v ∣ u ^ N := by
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  set Ωu := ∑ p ∈ u.primeFactors, u.factorization p with hΩu
  set Ωv := ∑ p ∈ v.primeFactors, v.factorization p with hΩv
  have hΩu_nn : ∀ p ∈ u.primeFactors, 0 ≤ u.factorization p := fun _ _ => Nat.zero_le _
  have hΩv_nn : ∀ p ∈ v.primeFactors, 0 ≤ v.factorization p := fun _ _ => Nat.zero_le _
  refine ⟨Ωu + Ωv, ?_, ?_⟩
  · have hpow : v ^ (Ωu + Ωv) ≠ 0 := pow_ne_zero _ hv0
    have hfle : u.factorization ≤ (v ^ (Ωu + Ωv)).factorization := by
      rw [Finsupp.le_def]
      intro p
      by_cases hp : p ∈ u.primeFactors
      · have hpp : p.Prime := (mem_primeFactors.mp hp).1
        have hpdvd : p ∣ u := (mem_primeFactors.mp hp).2.1
        have hpd1 : p ∣ rad u := (prime_dvd_rad hpp hu0).mpr hpdvd
        have hpd2 : p ∣ rad v := h ▸ hpd1
        have hpv : p ∣ v := (prime_dvd_rad hpp hv0).mp hpd2
        have h1vp : 1 ≤ v.factorization p := (hpp.dvd_iff_one_le_factorization hv0).mp hpv
        have hΩ : u.factorization p ≤ Ωu := Finset.single_le_sum hΩu_nn hp
        have hfin : (v ^ (Ωu + Ωv)).factorization p = (Ωu + Ωv) * v.factorization p := by
          rw [Nat.factorization_pow]
          simp [Finsupp.smul_apply, smul_eq_mul]
        rw [hfin]
        calc u.factorization p ≤ Ωu := hΩ
          _ ≤ Ωu * v.factorization p := Nat.le_mul_of_pos_right Ωu h1vp
          _ ≤ (Ωu + Ωv) * v.factorization p := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · have hfz : u.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, support_factorization]
          exact hp
        omega
    exact (Nat.factorization_le_iff_dvd hu0 hpow).mp hfle
  · have hpow : u ^ (Ωu + Ωv) ≠ 0 := pow_ne_zero _ hu0
    have hfle : v.factorization ≤ (u ^ (Ωu + Ωv)).factorization := by
      rw [Finsupp.le_def]
      intro p
      by_cases hp : p ∈ v.primeFactors
      · have hpp : p.Prime := (mem_primeFactors.mp hp).1
        have hpdvd : p ∣ v := (mem_primeFactors.mp hp).2.1
        have hpd1 : p ∣ rad v := (prime_dvd_rad hpp hv0).mpr hpdvd
        have hpd2 : p ∣ rad u := h ▸ hpd1
        have hpu : p ∣ u := (prime_dvd_rad hpp hu0).mp hpd2
        have h1up : 1 ≤ u.factorization p := (hpp.dvd_iff_one_le_factorization hu0).mp hpu
        have hΩ : v.factorization p ≤ Ωv := Finset.single_le_sum hΩv_nn hp
        have hfin : (u ^ (Ωu + Ωv)).factorization p = (Ωu + Ωv) * u.factorization p := by
          rw [Nat.factorization_pow]
          simp [Finsupp.smul_apply, smul_eq_mul]
        rw [hfin]
        calc v.factorization p ≤ Ωv := hΩ
          _ ≤ Ωv * u.factorization p := Nat.le_mul_of_pos_right Ωv h1up
          _ ≤ (Ωu + Ωv) * u.factorization p := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      · have hfz : v.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, support_factorization]
          exact hp
        omega
    exact (Nat.factorization_le_iff_dvd hv0 hpow).mp hfle

theorem t5 {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    rad u = rad v ↔ ∃ N : ℕ, u ∣ v ^ N ∧ v ∣ u ^ N :=
  ⟨t5_dvd_pow_of_rad_eq hu hv, t5_rad_eq_of_dvd_pow hu hv⟩

/-! ### Section 6 — T6 (parametrization by `k = d / R(y)`) -/

theorem t6_R_invariant {x y : ℕ} (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1))
    (h2 : rad (x + 2) = rad (y + 2)) : R x = R y := by
  unfold R
  rw [h0, h1, h2]

theorem t6_k_parametrization {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ y - x = k * R y ∧ k ≤ (y - 1) / R y := by
  obtain ⟨-, -, -, hR⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  have hdpos : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hRpos : 0 < R y := Nat.pos_of_ne_zero (R_ne_zero y)
  have hRle : R y ≤ y - x := Nat.le_of_dvd hdpos hR
  refine ⟨(y - x) / R y, Nat.div_pos hRle hRpos, ?_, ?_⟩
  · exact (Nat.div_mul_cancel hR).symm
  · rw [Nat.le_div_iff_mul_le hRpos]
    have hR' : R y = Nat.lcm (Nat.lcm (rad y) (rad (y + 1))) (rad (y + 2)) := rfl
    rw [hR'] at *
    rw [Nat.div_mul_cancel hR]
    omega


/-! ### Section 7 — T7 (pairwise-distinct squared witnesses; `d ≥ q0 q1 q2`) -/

theorem exists_sq_prime_of_not_squarefree {n : ℕ} (hn : n ≠ 0) (h : ¬ Squarefree n) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n := by
  rw [squarefree_iff_factorization_le_one hn] at h
  push_neg at h
  obtain ⟨p, hp⟩ := h
  have hpp : p.Prime := by
    by_contra hp'
    have hz : n.factorization p = 0 := (Nat.factorization_eq_zero_iff n p).mpr (Or.inl hp')
    omega
  exact ⟨p, hpp, (hpp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

theorem witness_pairwise_distinct {y : ℕ} {q0 q1 q2 : ℕ}
    (hq0 : q0.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h0 : q0 ^ 2 ∣ y) (h1 : q1 ^ 2 ∣ y + 1) (h2 : q2 ^ 2 ∣ y + 2) :
    q0 ≠ q1 ∧ q1 ≠ q2 ∧ q0 ≠ q2 := by
  have hdvd01 : q0 ≠ q1 := by
    rintro rfl
    have ha : q0 ∣ y := (dvd_pow_self q0 (by norm_num : (2 : ℕ) ≠ 0)).trans h0
    have hb : q0 ∣ y + 1 := (dvd_pow_self q0 (by norm_num : (2 : ℕ) ≠ 0)).trans h1
    have hsub := Nat.dvd_sub hb ha
    have hy1 : y + 1 - y = 1 := by omega
    rw [hy1] at hsub
    exact hq0.ne_one (Nat.dvd_one.mp hsub)
  have hdvd12 : q1 ≠ q2 := by
    rintro rfl
    have ha : q1 ∣ y + 1 := (dvd_pow_self q1 (by norm_num : (2 : ℕ) ≠ 0)).trans h1
    have hb : q1 ∣ y + 2 := (dvd_pow_self q1 (by norm_num : (2 : ℕ) ≠ 0)).trans h2
    have hsub := Nat.dvd_sub hb ha
    have hy2 : y + 2 - (y + 1) = 1 := by omega
    rw [hy2] at hsub
    exact hq1.ne_one (Nat.dvd_one.mp hsub)
  have hdvd02 : q0 ≠ q2 := by
    rintro rfl
    have hsub := Nat.dvd_sub h2 h0
    have hy2 : y + 2 - y = 2 := by omega
    rw [hy2] at hsub
    have hle : q0 ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hsub
    have hsq : 4 ≤ q0 ^ 2 := by
      have h2p : 2 ≤ q0 := hq0.two_le
      calc (4 : ℕ) = 2 * 2 := by norm_num
        _ ≤ q0 * q0 := Nat.mul_le_mul h2p h2p
        _ = q0 ^ 2 := (pow_two q0).symm
    omega
  exact ⟨hdvd01, hdvd12, hdvd02⟩

theorem t7_witness_prod_dvd {x y : ℕ} {q0 q1 q2 : ℕ}
    (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2))
    (hq0 : q0.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h0m : q0 ^ 2 ∣ y) (h1m : q1 ^ 2 ∣ y + 1) (h2m : q2 ^ 2 ∣ y + 2) :
    q0 * q1 * q2 ∣ y - x := by
  have hy0 : y ≠ 0 := by omega
  obtain ⟨-, -, -, hR⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  have hry0 : rad y ∣ y - x := (omega850_radical_reduction hx hxy h0 h1 h2).1
  have hry1 : rad (y + 1) ∣ y - x := (omega850_radical_reduction hx hxy h0 h1 h2).2.1
  have hry2 : rad (y + 2) ∣ y - x := (omega850_radical_reduction hx hxy h0 h1 h2).2.2.1
  have hq0y : q0 ∣ y := (dvd_pow_self q0 (by norm_num : (2 : ℕ) ≠ 0)).trans h0m
  have hq1y : q1 ∣ y + 1 := (dvd_pow_self q1 (by norm_num : (2 : ℕ) ≠ 0)).trans h1m
  have hq2y : q2 ∣ y + 2 := (dvd_pow_self q2 (by norm_num : (2 : ℕ) ≠ 0)).trans h2m
  have hq0rr : q0 ∣ rad y := (prime_dvd_rad hq0 hy0).mpr hq0y
  have hq1rr : q1 ∣ rad (y + 1) := (prime_dvd_rad hq1 (by omega)).mpr hq1y
  have hq2rr : q2 ∣ rad (y + 2) := (prime_dvd_rad hq2 (by omega)).mpr hq2y
  have hq0d : q0 ∣ y - x := hq0rr.trans hry0
  have hq1d : q1 ∣ y - x := hq1rr.trans hry1
  have hq2d : q2 ∣ y - x := hq2rr.trans hry2
  have hsq := witness_pairwise_distinct (y := y) hq0 hq1 hq2 h0m h1m h2m
  have hq01 : Nat.Coprime q0 q1 := (Nat.coprime_primes hq0 hq1).mpr hsq.1
  have hq12 : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr hsq.2.1
  have hq02c : Nat.Coprime q0 q2 := (Nat.coprime_primes hq0 hq2).mpr hsq.2.2
  have hq01q2 : Nat.Coprime (q0 * q1) q2 := Nat.Coprime.mul_left hq02c hq12
  have hq0q1 : q0 * q1 ∣ y - x := Nat.Coprime.mul_dvd_of_dvd_of_dvd hq01 hq0d hq1d
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hq01q2 hq0q1 hq2d

theorem t7_d_ge_witness_prod {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x + 1) = rad (y + 1)) (h2 : rad (x + 2) = rad (y + 2)) :
    ∃ q0 q1 q2 : ℕ, q0.Prime ∧ q1.Prime ∧ q2.Prime ∧
      q0 ≠ q1 ∧ q1 ≠ q2 ∧ q0 ≠ q2 ∧ q0 * q1 * q2 ≤ y - x := by
  obtain ⟨hns_y, hns_y1, hns_y2⟩ := omega850_nonsquarefree hx hxy h0 h1 h2
  obtain ⟨q0, hq0, h0m⟩ := exists_sq_prime_of_not_squarefree (show y ≠ 0 by omega) hns_y
  obtain ⟨q1, hq1, h1m⟩ := exists_sq_prime_of_not_squarefree (show y + 1 ≠ 0 by omega) hns_y1
  obtain ⟨q2, hq2, h2m⟩ := exists_sq_prime_of_not_squarefree (show y + 2 ≠ 0 by omega) hns_y2
  have hsq := witness_pairwise_distinct (y := y) hq0 hq1 hq2 h0m h1m h2m
  have hdvd := t7_witness_prod_dvd hx hxy h0 h1 h2 hq0 hq1 hq2 h0m h1m h2m
  exact ⟨q0, q1, q2, hq0, hq1, hq2, hsq.1, hsq.2.1, hsq.2.2,
    Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdvd⟩

/-! ### Section 8 — T8 (CRT constructions of all-nonsquarefree triples) -/

theorem not_squarefree_of_sq_dvd {q n : ℕ} (hq : q.Prime) (h : q ^ 2 ∣ n) (hn : n ≠ 0) :
    ¬ Squarefree n := by
  rw [squarefree_iff_factorization_le_one hn]
  intro hsq
  have h2 := (hq.pow_dvd_iff_le_factorization hn).mp h
  have h1 := hsq q
  omega

theorem t8_crt_triple {p0 p1 p2 : ℕ} (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ z : ℕ, p0 ^ 2 ∣ z ∧ p1 ^ 2 ∣ z + 1 ∧ p2 ^ 2 ∣ z + 2 := by
  have hcop01 : Nat.Coprime (p0 ^ 2) (p1 ^ 2) := Nat.coprime_pow_primes 2 2 hp0 hp1 h01
  have hcop02 : Nat.Coprime (p0 ^ 2) (p2 ^ 2) := Nat.coprime_pow_primes 2 2 hp0 hp2 h02
  have hcop12 : Nat.Coprime (p1 ^ 2) (p2 ^ 2) := Nat.coprime_pow_primes 2 2 hp1 hp2 h12
  obtain ⟨k1, hk10, hk1⟩ := Nat.chineseRemainder hcop01 0 (p1 ^ 2 - 1)
  have hcop2 : Nat.Coprime (p0 ^ 2 * p1 ^ 2) (p2 ^ 2) := Nat.Coprime.mul_left hcop02 hcop12
  obtain ⟨z, hz, hz2⟩ := Nat.chineseRemainder hcop2 k1 (p2 ^ 2 - 2)
  have hp1p : 1 ≤ p1 := by have := hp1.two_le; omega
  have hp2p : 1 ≤ p2 := by have := hp2.two_le; omega
  refine ⟨z, ?_, ?_, ?_⟩
  · have hz0 : z ≡ 0 [MOD p0 ^ 2] := by
      have h1' : z ≡ k1 [MOD p0 ^ 2] := hz.of_dvd (dvd_mul_right (p0 ^ 2) (p1 ^ 2))
      exact h1'.trans hk10
    exact Nat.modEq_zero_iff_dvd.mp hz0
  · have hz1 : z ≡ p1 ^ 2 - 1 [MOD p1 ^ 2] := by
      have h1' : z ≡ k1 [MOD p1 ^ 2] := hz.of_dvd (dvd_mul_left (p1 ^ 2) (p0 ^ 2))
      exact h1'.trans hk1
    have hadd := Nat.ModEq.add hz1 (Nat.ModEq.refl 1)
    have hmod1 : p1 ^ 2 - 1 + 1 = p1 ^ 2 := by
      have h1 : 1 ≤ p1 ^ 2 := by nlinarith [hp1.two_le]
      omega
    rw [hmod1] at hadd
    exact Nat.modEq_zero_iff_dvd.mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  · have hadd := Nat.ModEq.add hz2 (Nat.ModEq.refl 2)
    have hmod2 : p2 ^ 2 - 2 + 2 = p2 ^ 2 := by
      have h2 : 2 ≤ p2 ^ 2 := by nlinarith [hp2.two_le]
      omega
    rw [hmod2] at hadd
    exact Nat.modEq_zero_iff_dvd.mp (hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

theorem t8_not_squarefree_triple {p0 p1 p2 : ℕ} (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ y : ℕ, ¬ Squarefree y ∧ ¬ Squarefree (y + 1) ∧ ¬ Squarefree (y + 2) := by
  obtain ⟨z, h0, h1, h2⟩ := t8_crt_triple hp0 hp1 hp2 h01 h02 h12
  have hMpos : 0 < p0 ^ 2 * p1 ^ 2 * p2 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp0.pos 2) (pow_pos hp1.pos 2)) (pow_pos hp2.pos 2)
  have hp0M : p0 ^ 2 ∣ p0 ^ 2 * p1 ^ 2 * p2 ^ 2 :=
    (dvd_mul_right (p0 ^ 2) (p1 ^ 2)).trans (dvd_mul_right _ _)
  have hp1M : p1 ^ 2 ∣ p0 ^ 2 * p1 ^ 2 * p2 ^ 2 :=
    (dvd_mul_left (p1 ^ 2) (p0 ^ 2)).trans (dvd_mul_right _ _)
  have hp2M : p2 ^ 2 ∣ p0 ^ 2 * p1 ^ 2 * p2 ^ 2 := dvd_mul_left (p2 ^ 2) _
  have hM1 : 1 ≤ p0 ^ 2 * p1 ^ 2 * p2 ^ 2 := hMpos
  refine ⟨z + p0 ^ 2 * p1 ^ 2 * p2 ^ 2, ?_, ?_, ?_⟩
  · exact not_squarefree_of_sq_dvd hp0 (dvd_add h0 hp0M) (by omega)
  · have h := dvd_add h1 hp1M
    have hrw : z + 1 + p0 ^ 2 * p1 ^ 2 * p2 ^ 2 = z + p0 ^ 2 * p1 ^ 2 * p2 ^ 2 + 1 := by omega
    rw [hrw] at h
    exact not_squarefree_of_sq_dvd hp1 h (by omega)
  · have h := dvd_add h2 hp2M
    have hrw : z + 2 + p0 ^ 2 * p1 ^ 2 * p2 ^ 2 = z + p0 ^ 2 * p1 ^ 2 * p2 ^ 2 + 2 := by omega
    rw [hrw] at h
    exact not_squarefree_of_sq_dvd hp2 h (by omega)

theorem t8_infinite_family {p0 p1 p2 : ℕ} (N : ℕ) (hp0 : p0.Prime) (hp1 : p1.Prime)
    (hp2 : p2.Prime) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ y : ℕ, N ≤ y ∧ ¬ Squarefree y ∧ ¬ Squarefree (y + 1) ∧ ¬ Squarefree (y + 2) := by
  obtain ⟨z, h0, h1, h2⟩ := t8_crt_triple hp0 hp1 hp2 h01 h02 h12
  have hMpos : 0 < p0 ^ 2 * p1 ^ 2 * p2 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp0.pos 2) (pow_pos hp1.pos 2)) (pow_pos hp2.pos 2)
  have hp0M : p0 ^ 2 ∣ (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) :=
    dvd_mul_of_dvd_right ((dvd_mul_right (p0 ^ 2) (p1 ^ 2)).trans (dvd_mul_right _ _)) _
  have hp1M : p1 ^ 2 ∣ (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) :=
    dvd_mul_of_dvd_right ((dvd_mul_left (p1 ^ 2) (p0 ^ 2)).trans (dvd_mul_right _ _)) _
  have hp2M : p2 ^ 2 ∣ (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) :=
    dvd_mul_of_dvd_right (dvd_mul_left (p2 ^ 2) _) _
  have hN1M : N + 1 ≤ (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) :=
    Nat.le_mul_of_pos_right (N + 1) hMpos
  have hM1 : 1 ≤ p0 ^ 2 * p1 ^ 2 * p2 ^ 2 := hMpos
  refine ⟨z + (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2), ?_, ?_, ?_, ?_⟩
  · omega
  · exact not_squarefree_of_sq_dvd hp0 (dvd_add h0 hp0M) (by omega)
  · have h := dvd_add h1 hp1M
    have hrw : z + 1 + (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2)
        = z + (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) + 1 := by omega
    rw [hrw] at h
    exact not_squarefree_of_sq_dvd hp1 h (by omega)
  · have h := dvd_add h2 hp2M
    have hrw : z + 2 + (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2)
        = z + (N + 1) * (p0 ^ 2 * p1 ^ 2 * p2 ^ 2) + 2 := by omega
    rw [hrw] at h
    exact not_squarefree_of_sq_dvd hp2 h (by omega)

end Omega850
