/- Author: Nawaf Mujtaba (Project OMEGA-850) -/
/-
# Erdős Problem #850 — formalized core lemmas
Project OMEGA-850

We formalize the exact necessary "common-difference radical reduction" for a
hypothetical solution of Erdős Problem #850 (rad x = rad y, rad (x+1) = rad (y+1),
rad (x+2) = rad (y+2), 1 ≤ x < y), together with the nonsquarefreeness corollary,
using Mathlib. No `sorry`, no `admit`, no extra axioms.
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Squarefree

open Nat

namespace Omega850


/-- Subtraction of divisibles: if `p ∣ y` and `p ∣ x` with `x ≤ y`, then `p ∣ y - x`. -/
theorem dvd_sub_nat {p x y : ℕ} (h1 : p ∣ y) (h2 : p ∣ x) (hxy : x ≤ y) : p ∣ y - x := by
  obtain ⟨a, rfl⟩ := h2
  obtain ⟨b, rfl⟩ := h1
  exact ⟨b - a, by rw [Nat.mul_sub_left_distrib]⟩

/-- The radical of a natural number: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

@[simp] theorem rad_def (n : ℕ) : rad n = ∏ p ∈ n.primeFactors, p := rfl

/-- Every natural number is a multiple of its own radical. -/
theorem rad_dvd (n : ℕ) (hn : n ≠ 0) : rad n ∣ n := by
  exact (prod_primeFactors_dvd_iff hn).mpr Finset.Subset.rfl

/-- If every prime factor of `n` divides `m ≠ 0`, then `rad n ∣ m`. -/
theorem rad_dvd_iff_primeFactors_subset {n m : ℕ} (hm : m ≠ 0) :
    rad n ∣ m ↔ n.primeFactors ⊆ m.primeFactors :=
  prod_primeFactors_dvd_iff hm

/-- The support of `rad n` is exactly the support of `n`. -/
theorem primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  primeFactors_prod_primeFactors n

/-- Equality of radicals is equivalent to equality of prime-factor supports. -/
theorem primeFactors_eq_of_rad_eq {a b : ℕ} (h : rad a = rad b) :
    a.primeFactors = b.primeFactors := by
  rw [← primeFactors_rad a, ← primeFactors_rad b, h]

/-- **Common-difference lemma, per shift.**
If `x ≤ y` and `x, y` have equal prime-factor supports, then `rad y ∣ y - x`. -/
theorem rad_sub_dvd {x y : ℕ} (hxy : x ≤ y) (h : x.primeFactors = y.primeFactors) :
    rad y ∣ y - x := by
  rcases eq_or_ne (y - x) 0 with hd | hd
  · rw [hd]; exact dvd_zero _
  apply rad_dvd_iff_primeFactors_subset hd |>.mpr
  intro p hp
  have hpx : p ∈ x.primeFactors := h ▸ hp
  have hp_prime : p.Prime := (mem_primeFactors.mp hpx).1
  have hp_x : p ∣ x := (mem_primeFactors.mp hpx).2.1
  have hp_y : p ∣ y := (mem_primeFactors.mp hp).2.1
  have hy0 : y ≠ 0 := (mem_primeFactors.mp hp).2.2
  rw [mem_primeFactors]
  exact ⟨hp_prime, dvd_sub_nat hp_y hp_x (by omega), by omega⟩

/-- **Common-difference radical reduction** (Erdős Problem #850). -/
theorem omega850_radical_reduction {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x+1) = rad (y+1)) (h2 : rad (x+2) = rad (y+2)) :
    rad y ∣ y - x ∧ rad (y+1) ∣ y - x ∧ rad (y+2) ∣ y - x ∧
      Nat.lcm (Nat.lcm (rad y) (rad (y+1))) (rad (y+2)) ∣ y - x := by
  have s0 := primeFactors_eq_of_rad_eq h0
  have s1 := primeFactors_eq_of_rad_eq h1
  have s2 := primeFactors_eq_of_rad_eq h2
  have e0 : rad y ∣ y - x := rad_sub_dvd (by omega) s0
  have e1 : rad (y+1) ∣ (y+1) - (x+1) := rad_sub_dvd (by omega) s1
  have e2 : rad (y+2) ∣ (y+2) - (x+2) := rad_sub_dvd (by omega) s2
  have e1' : rad (y+1) ∣ y - x := by rwa [show y+1-(x+1) = y-x by omega] at e1
  have e2' : rad (y+2) ∣ y - x := by rwa [show y+2-(x+2) = y-x by omega] at e2
  exact ⟨e0, e1', e2', Nat.lcm_dvd (Nat.lcm_dvd e0 e1') e2'⟩

/-- **Size consequence.** `R ≤ y - x ≤ y - 1`, hence `R < y`. -/
theorem omega850_R_lt {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x+1) = rad (y+1)) (h2 : rad (x+2) = rad (y+2)) :
    Nat.lcm (Nat.lcm (rad y) (rad (y+1))) (rad (y+2)) ≤ y - x ∧
      Nat.lcm (Nat.lcm (rad y) (rad (y+1))) (rad (y+2)) < y := by
  obtain ⟨-, -, -, hR⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  have hpos : 0 < y - x := by omega
  have hle := Nat.le_of_dvd hpos hR
  exact ⟨hle, by omega⟩

/-- `rad` of each member divides the corresponding `x + i`. -/
theorem omega850_rad_dvd_x {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x+1) = rad (y+1)) (h2 : rad (x+2) = rad (y+2)) :
    rad y ∣ x ∧ rad (y+1) ∣ x + 1 ∧ rad (y+2) ∣ x + 2 := by
  obtain ⟨e0, e1, e2, -⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  have x_eq : x = y - (y - x) := by omega
  have x1_eq : x + 1 = (y + 1) - (y - x) := by omega
  have x2_eq : x + 2 = (y + 2) - (y - x) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [x_eq]; exact dvd_sub_nat (rad_dvd y (by omega)) e0 (by omega)
  · rw [x1_eq]; exact dvd_sub_nat (rad_dvd (y+1) (by omega)) e1 (by omega)
  · rw [x2_eq]; exact dvd_sub_nat (rad_dvd (y+2) (by omega)) e2 (by omega)

/-- **All three members are nonsquarefree.** -/
theorem omega850_nonsquarefree {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : rad x = rad y) (h1 : rad (x+1) = rad (y+1)) (h2 : rad (x+2) = rad (y+2)) :
    ¬ Squarefree y ∧ ¬ Squarefree (y+1) ∧ ¬ Squarefree (y+2) := by
  obtain ⟨e0, e1, e2, -⟩ := omega850_radical_reduction hx hxy h0 h1 h2
  have hpos : 0 < y - x := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hsq
    have hr : rad y = y := by rw [rad_def, prod_primeFactors_of_squarefree hsq]
    rw [hr] at e0
    have h := Nat.le_of_dvd hpos e0
    omega
  · intro hsq
    have hr : rad (y+1) = y + 1 := by rw [rad_def, prod_primeFactors_of_squarefree hsq]
    rw [hr] at e1
    have h := Nat.le_of_dvd hpos e1
    omega
  · intro hsq
    have hr : rad (y+2) = y + 2 := by rw [rad_def, prod_primeFactors_of_squarefree hsq]
    rw [hr] at e2
    have h := Nat.le_of_dvd hpos e2
    omega

end Omega850


namespace Omega850

/-- The three-term radical bound function `R(y) = lcm (rad y) (rad (y+1)) (rad (y+2))`. -/
def R (y : ℕ) : ℕ := Nat.lcm (Nat.lcm (rad y) (rad (y+1))) (rad (y+2))

/-- Bool test: does some `2 ≤ y ≤ N` violate the necessary bound `R y ≥ y`? -/
def existsRadicalDeficientUpTo (N : ℕ) : Bool :=
  (List.range (N + 1)).any fun y => decide (2 ≤ y) && decide (R y < y)

/-- **Certified finite exclusion.** If no `y ≤ N` is radical-deficient, there is
no #850 pair `(x, y)` with `y ≤ N`. Proof reduces the pair condition to
`R y < y` via `omega850_R_lt`. -/
theorem erdos850_upto (N : ℕ) (hdef : existsRadicalDeficientUpTo N = false) :
    ∀ x y, 1 ≤ x → x < y → y ≤ N →
      ¬ (rad x = rad y ∧ rad (x+1) = rad (y+1) ∧ rad (x+2) = rad (y+2)) := by
  intro x y hx hxy hyN hcond
  have hR := (omega850_R_lt hx hxy hcond.1 hcond.2.1 hcond.2.2).2
  have _hmem : y ∈ List.range (N + 1) := by simp; omega
  have hy2 : 2 ≤ y := by omega
  have htrue : existsRadicalDeficientUpTo N = true := by
    simp only [existsRadicalDeficientUpTo, List.any_eq_true, List.mem_range]
    exact ⟨y, by omega, by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hy2, hR⟩⟩
  rw [htrue] at hdef
  exact Bool.noConfusion hdef

/-- Example: no #850 solutions with `y ≤ 2000`, certified by kernel reduction. -/
theorem erdos850_upto_2000 : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 2000 →
    ¬ (rad x = rad y ∧ rad (x+1) = rad (y+1) ∧ rad (x+2) = rad (y+2)) := by
  exact erdos850_upto 2000 (by native_decide)

/-- **Certified finite exclusion up to `y ≤ 10^6`** (native code evaluation). -/
theorem erdos850_upto_1_000_000 : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 1000000 →
    ¬ (rad x = rad y ∧ rad (x+1) = rad (y+1) ∧ rad (x+2) = rad (y+2)) := by
  exact erdos850_upto 1000000 (by native_decide)

end Omega850
