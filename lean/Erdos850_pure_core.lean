/- Author: Nawaf Mujtaba (Project OMEGA-850) -/
/-
  Erdos850.lean
  Verified core artifacts for Erdős Problem #850 (https://www.erdosproblems.com/850).
  Pure Lean 4 core — no Mathlib, no `sorry`, no `native_decide`. Standard axioms only.

  THEOREM D2 (hypothesis-encoded k = 1 case of #850).
    Let x < y, d := y - x, and suppose there exist r₀ r₁ r₂ q'₀ q'₁ q'₂ q₀ q₁ q₂ : ℕ with
      x = r₀ q'₀,  x+1 = r₁ q'₁,  x+2 = r₂ q'₂,
      y = r₀ q₀,   y+1 = r₁ q₁,   y+2 = r₂ q₂,
      y = x + d,   rᵢ ∣ d,        qᵢ = q'ᵢ + d / rᵢ,   q'ᵢ ≥ 1.
    Then  d + r₀ ≤ y  ∧  d + r₁ ≤ y + 1  ∧  d + r₂ ≤ y + 2  ∧  3d + r₀ + r₁ + r₂ ≤ 3y + 3.
    (This is THEOREM D2 of notes/erdos850_research_note.md; T1 is not re-proved —
     the hypothesis rᵢ ∣ d encodes its content for k = 1.)

  THEOREM A (bounded formal certificate). Every m ∈ [2,400] satisfying 2·q(m)³ > m·(m−1)
    has some prime exponent ≥ 4, or is a perfect cube, or equals 4·d³.
    Checked by kernel evaluation over the finite range (`decide`), then reflected to Prop.
-/

namespace Erdos850

/-! ## Part 1 — Theorem D2 -/

theorem d2_bounds
    (x y d r₀ r₁ r₂ q'₀ q'₁ q'₂ q₀ q₁ q₂ : Nat)
    (hx : x = r₀ * q'₀) (hx1 : x + 1 = r₁ * q'₁) (hx2 : x + 2 = r₂ * q'₂)
    (hy : y = r₀ * q₀) (hy1 : y + 1 = r₁ * q₁) (hy2 : y + 2 = r₂ * q₂)
    (hdy : y = x + d)
    (hd0 : r₀ ∣ d) (hd1 : r₁ ∣ d) (hd2 : r₂ ∣ d)
    (hq0 : q₀ = q'₀ + d / r₀) (hq1 : q₁ = q'₁ + d / r₁) (hq2 : q₂ = q'₂ + d / r₂)
    (hp0 : 1 ≤ q'₀) (hp1 : 1 ≤ q'₁) (hp2 : 1 ≤ q'₂) :
    d + r₀ ≤ y ∧ d + r₁ ≤ y + 1 ∧ d + r₂ ≤ y + 2 ∧ 3 * d + r₀ + r₁ + r₂ ≤ 3 * y + 3 := by
  have e0 : r₀ * (d / r₀) = d := Nat.mul_div_cancel' hd0
  have e1 : r₁ * (d / r₁) = d := Nat.mul_div_cancel' hd1
  have e2 : r₂ * (d / r₂) = d := Nat.mul_div_cancel' hd2
  have b0 : y = r₀ * q'₀ + d := by rw [hy, hq0, Nat.mul_add, e0]
  have b1 : y + 1 = r₁ * q'₁ + d := by rw [hy1, hq1, Nat.mul_add, e1]
  have b2 : y + 2 = r₂ * q'₂ + d := by rw [hy2, hq2, Nat.mul_add, e2]
  have s0 : r₀ ≤ r₀ * q'₀ := by
    have := Nat.mul_le_mul (Nat.le_refl r₀) hp0
    rwa [Nat.mul_one] at this
  have s1 : r₁ ≤ r₁ * q'₁ := by
    have := Nat.mul_le_mul (Nat.le_refl r₁) hp1
    rwa [Nat.mul_one] at this
  have s2 : r₂ ≤ r₂ * q'₂ := by
    have := Nat.mul_le_mul (Nat.le_refl r₂) hp2
    rwa [Nat.mul_one] at this
  have t0 : d + r₀ ≤ y := by rw [b0]; omega
  have t1 : d + r₁ ≤ y + 1 := by rw [b1]; omega
  have t2 : d + r₂ ≤ y + 2 := by rw [b2]; omega
  refine ⟨t0, t1, t2, ?_⟩
  omega

/-! ## Part 2 — executable q(m) and Theorem A certified on [2,400] -/

structure QD where
  q : Nat := 1
  maxExp : Nat := 0
  deriving DecidableEq

/-- exponent of p in m, by trial division, with fuel -/
def exponent (m p : Nat) : Nat := go m p 0 (m + 1)
where
  go : Nat → Nat → Nat → Nat → Nat
    | _, _, a, 0 => a
    | 0, _, a, _ => a
    | m, p, a, fuel + 1 => if p ≥ 2 ∧ m % p == 0 then go (m / p) p (a + 1) fuel else a

/-- q(m) = ∏_{p^a ∥ m} p^{a−1}, plus the maximal prime exponent; fuel-bounded trial division -/
def qData (m : Nat) : QD := go m 2 m
where
  go : Nat → Nat → Nat → QD
    | _, _, 0 => { q := 1, maxExp := 0 }            -- fuel exhausted (unreachable with fuel = m)
    | 1, _, _ => { q := 1, maxExp := 0 }
    | m, p, fuel + 1 =>
      if p * p > m then
        { q := 1, maxExp := (if m == 1 then 0 else 1) }  -- leftover cofactor: prime, exponent 1
      else if m % p == 0 then
        let a := exponent m p
        let rest := go (m / p ^ a) (p + 1) fuel
        { q := rest.q * p ^ (a - 1), maxExp := Nat.max rest.maxExp a }
      else go m (p + 1) fuel

def isCubeB (m : Nat) : Bool := (List.range 10).any (fun c => c * c * c == m)
def fourCubeB (m : Nat) : Bool := (List.range 10).any (fun d => d * d * d * 4 == m)
def exp4B (m : Nat) : Bool := decide (4 ≤ (qData m).maxExp)
def inequalityHolds (m : Nat) : Bool := decide (2 * (qData m).q ^ 3 > m * (m - 1))
def trichotomy (m : Nat) : Bool := exp4B m || isCubeB m || fourCubeB m

set_option maxRecDepth 100000
/-- kernel-checked finite verification over m ∈ [2,400] -/
theorem theoremA_bounded :
    ((List.range' 2 399).all (fun m => !inequalityHolds m || trichotomy m)) = true := by
  decide

end Erdos850

#print axioms Erdos850.d2_bounds
#print axioms Erdos850.theoremA_bounded
