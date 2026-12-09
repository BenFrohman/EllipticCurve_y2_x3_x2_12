/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Real.Irrational
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import EllipticCurve_y2_x3_x2_12.LiuPass.Curve

/-!
# Discriminant, bad primes and rational 2-power torsion of `E : y² = x³ + x² − 12`

Kernel-checked here, with the group law of Mathlib's `WeierstrassCurve.Affine.Point`:
* `discriminant_eq`, `singular_reduction_iff`: `Δ = −61440 = −2¹²·3·5`, and for a prime `p` the
  reduction of this model mod `p` is singular iff `p ∈ {2, 3, 5}`;
* `T2_facts`, `cubic_rat_root_unique`, `two_torsion`: `T = (2, 0)` is nonsingular with `2T = 0`,
  `x = 2` is the only rational root of `x³ + x² − 12`, and every `P ∈ E(ℚ)` with `2P = 0` is
  `O` or `T`;
* `no_half_T2`: no `P ∈ E(ℚ)` has `2P = T` (the doubling formula reduces this to
  `(x² − 4x − 12)² = 0`, i.e. `x ∈ {6, −2}`, and neither `240` nor `−16` is a rational square);
* `torsion_of_injective_red`: if the torsion subgroup injects homomorphically into some group of
  order `8` (as `E(ℚ)_tors` does into `E(𝔽₇)` by reduction, which is NOT formalized here), then
  `E(ℚ)_tors = {O, T}`.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace Torsion

open WeierstrassCurve WeierstrassCurve.Affine LiuPass

/-- `Δ(E) = −61440 = −2¹²·3·5`. -/
theorem discriminant_eq : (E ℚ).Δ = -61440 ∧ (61440 : ℤ) = 2 ^ 12 * 3 * 5 :=
  ⟨E_Δ ℚ, by norm_num⟩

/-- For a prime `p`, the reduction of this model mod `p` is singular iff `p ∈ {2, 3, 5}`. -/
theorem singular_reduction_iff (p : ℕ) [Fact p.Prime] :
    (E (ZMod p)).Δ = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  constructor
  · intro h
    have hdvd : p ∣ 30 := by
      by_contra hn
      exact E_Δ_ne_zero p hn h
    have hp : p.Prime := Fact.out
    have hle : p ≤ 30 := Nat.le_of_dvd (by norm_num) hdvd
    clear h
    interval_cases p <;> first | omega | (exfalso; norm_num at hp)
  · rintro (rfl | rfl | rfl) <;> rw [E_Δ] <;> decide

/-- `T = (2, 0)` is a nonsingular point of `E(ℚ)` and `2T = 0`. -/
theorem T2_facts :
    (E ℚ).toAffine.Nonsingular 2 0 ∧ T₂ ℚ two_ne_zero + T₂ ℚ two_ne_zero = 0 :=
  ⟨nonsingular_two_zero two_ne_zero, T₂_add_self two_ne_zero⟩

/-- `x = 2` is the unique rational root of `x³ + x² − 12`. -/
theorem cubic_rat_root_unique (x : ℚ) (hx : x ^ 3 + x ^ 2 - 12 = 0) : x = 2 := by
  have h : (x - 2) * ((x + 3 / 2) ^ 2 + 15 / 4) = 0 := by linear_combination hx
  rcases mul_eq_zero.1 h with h1 | h1
  · linarith
  · nlinarith [sq_nonneg (x + 3 / 2)]

lemma negY_E (x y : ℚ) : (E ℚ).toAffine.negY x y = -y := by
  simp [E]

lemma equation_E {x y : ℚ} (h : (E ℚ).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + x ^ 2 - 12 := by
  have he := ((nonsingular_iff' x y).1 h).1
  rw [equation_iff'] at he
  simp only [E, WeierstrassCurve.toAffine] at he
  linear_combination he

/-- Every rational point `P` with `2P = 0` is `O` or `T = (2, 0)`. -/
theorem two_torsion (P : (E ℚ).toAffine.Point) (hP : P + P = 0) :
    P = 0 ∨ P = T₂ ℚ two_ne_zero := by
  rcases P with _ | @⟨x, y, h⟩
  · exact Or.inl rfl
  · by_cases hy : y = (E ℚ).toAffine.negY x y
    · right
      have hy0 : y = 0 := by rw [negY_E] at hy; linarith
      subst hy0
      have hx : x = 2 :=
        cubic_rat_root_unique x (by have := equation_E h; linear_combination -this)
      subst hx
      rfl
    · exact absurd hP (by rw [Point.add_self_of_Y_ne hy]; exact Point.some_ne_zero _)

/-- `240` is not the square of a rational number. -/
theorem rat_sq_ne_240 (y : ℚ) : y ^ 2 ≠ 240 := by
  intro hy
  have hirr : Irrational (y : ℝ) := by
    refine irrational_nrt_of_notint_nrt 2 240 ?_ ?_ (by norm_num)
    · exact_mod_cast hy
    · rintro ⟨z, hz⟩
      have hzq : (z : ℚ) = y := by exact_mod_cast hz.symm
      have hz2 : z ^ 2 = 240 := by
        have h' : (z : ℚ) ^ 2 = 240 := by rw [hzq]; exact hy
        exact_mod_cast h'
      have h9 : ((z ^ 2 : ℤ) : ZMod 9) = ((240 : ℤ) : ZMod 9) := by rw [hz2]
      push_cast at h9
      have key : ∀ w : ZMod 9, w ^ 2 ≠ 240 := by decide
      exact key _ h9
  exact hirr ⟨y, rfl⟩

/-- No rational point `P` satisfies `2P = T`; hence `E(ℚ)` has no point of order `4`. -/
theorem no_half_T2 (P : (E ℚ).toAffine.Point) : P + P ≠ T₂ ℚ two_ne_zero := by
  rcases P with _ | @⟨x, y, h⟩
  · exact fun hP => T₂_ne_zero two_ne_zero hP.symm
  · by_cases hy : y = (E ℚ).toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy]
      exact fun h0 => T₂_ne_zero two_ne_zero h0.symm
    · rw [Point.add_self_of_Y_ne hy]
      intro hP
      unfold T₂ at hP
      injection hP with hX hY
      have hy0 : y ≠ 0 := fun h0 => hy (by rw [negY_E, h0, neg_zero])
      obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = (E ℚ).toAffine.slope x x y y := ⟨_, rfl⟩
      rw [← hℓdef] at hX
      have hden : y - (E ℚ).toAffine.negY x y = 2 * y := by rw [negY_E]; ring
      have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy0
      have hℓ : ℓ * (2 * y) = 3 * x ^ 2 + 2 * x := by
        rw [hℓdef, slope_of_Y_ne rfl hy, hden, div_mul_cancel₀ _ h2y]
        simp only [E, WeierstrassCurve.toAffine]
        ring
      have h1 : ℓ ^ 2 = 2 * x + 3 := by
        simp only [addX, E, WeierstrassCurve.toAffine] at hX
        linear_combination hX
      have h3 := equation_E h
      have hq : (x ^ 2 - 4 * x - 12) ^ 2 = 0 := by
        linear_combination (-(ℓ * (2 * y) + 3 * x ^ 2 + 2 * x)) * hℓ + 4 * y ^ 2 * h1 +
          4 * (2 * x + 3) * h3
      have hq' : (x - 6) * (x + 2) = 0 := by
        have h0 := (pow_eq_zero_iff two_ne_zero).1 hq
        linear_combination h0
      rcases mul_eq_zero.1 hq' with h6 | h2
      · have hx6 : x = 6 := by linarith
        have h240 : y ^ 2 = 240 := by rw [h3, hx6]; norm_num
        exact rat_sq_ne_240 y h240
      · have hx2 : x = -2 := by linarith
        have h16 : y ^ 2 = -16 := by rw [h3, hx2]; norm_num
        nlinarith [sq_nonneg y]

/-- `E(ℚ)` has no point of order `4`: `4Q = 0` forces `2Q = 0`. -/
theorem no_order_four (Q : (E ℚ).toAffine.Point) (h : (Q + Q) + (Q + Q) = 0) : Q + Q = 0 := by
  rcases two_torsion (Q + Q) h with h' | h'
  · exact h'
  · exact absurd h' (no_half_T2 Q)

/-- **Torsion, conditional on reduction.** If the torsion subgroup of `E(ℚ)` injects
homomorphically into a finite abelian group of order `8` (for `E(𝔽₇)` this is the classical
injectivity of reduction on torsion, which is a hypothesis here), then `E(ℚ)_tors = {O, T}`. -/
theorem torsion_of_injective_red {H : Type*} [AddCommGroup H] [Fintype H]
    (hH : Fintype.card H = 8)
    (red : AddCommGroup.torsion (E ℚ).toAffine.Point →+ H) (hred : Function.Injective red) :
    ∀ P ∈ AddCommGroup.torsion (E ℚ).toAffine.Point, P = 0 ∨ P = T₂ ℚ two_ne_zero := by
  intro P hP
  have h8 : (8 : ℕ) • (⟨P, hP⟩ : AddCommGroup.torsion (E ℚ).toAffine.Point) = 0 := by
    apply hred
    rw [map_nsmul, map_zero, ← hH]
    exact card_nsmul_eq_zero
  have hP8 : (8 : ℕ) • P = 0 := by
    have := congrArg Subtype.val h8
    simpa using this
  have e8 : (8 : ℕ) • P = ((P + P) + (P + P)) + ((P + P) + (P + P)) := by abel
  have hA := two_torsion ((P + P) + (P + P)) (by rw [← e8]; exact hP8)
  have h4 : (P + P) + (P + P) = 0 := by
    rcases hA with h | h
    · exact h
    · exact absurd h (no_half_T2 (P + P))
  rcases two_torsion (P + P) h4 with h | h
  · exact two_torsion P h
  · exact absurd h (no_half_T2 P)

end Torsion

end EllipticCurve_y2_x3_x2_12
