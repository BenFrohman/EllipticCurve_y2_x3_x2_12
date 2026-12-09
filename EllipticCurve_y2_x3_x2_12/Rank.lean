/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Local obstruction for the dual Selmer space C'_3

The homogeneous space C'_3 : w² = 3u⁴ - 14u²v² - 5v⁴ has no primitive solutions modulo 64.
This is the local obstruction at 2 for the coset d₁ = 3.

The translation `x = X + 2` takes `E : y² = x³ + x² − 12` to `y² = X(X² + 7X + 16)`
(`translate_model`). For the 2-isogeny `φ` with kernel `{O, (2,0)}` the homogeneous spaces are
`C_{b₁} : N² = b₁M⁴ + 7M²e² + (16/b₁)e⁴`. The three non-trivial ones have no primitive
solutions modulo `64` (`b₁ = −1`), `32` (`b₁ = −2`) and `3` (`b₁ = 2`).
The dual Selmer group order and the rank statement remain parameterized.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace Rank

theorem dual_phi_space_3_insoluble_mod64 :
    ∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      w ^ 2 ≠ 3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4 := by
  -- The values of the quartic on primitive pairs mod 64 ...
  have hT : ∀ u v : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4 ∈
        ({3, 11, 19, 27, 35, 43, 48, 51, 59} : Finset (ZMod 64)) := by
    decide +kernel
  -- ... are all non-squares mod 64.
  have hS : ∀ w : ZMod 64,
      w ^ 2 ∉ ({3, 11, 19, 27, 35, 43, 48, 51, 59} : Finset (ZMod 64)) := by
    decide +kernel
  intro u v w h heq
  exact hS w (heq ▸ hT u v h)

theorem rank_eq_zero_of_two_descent
    (r selPhi selDualPhi shaPhi shaDualPhi : ℕ)
    (hdescent : 2 ^ r * 4 * shaPhi * shaDualPhi = selPhi * selDualPhi)
    (hselPhi : selPhi = 1)
    (hselDualPhi : selDualPhi = 4)
    (hsha1 : 1 ≤ shaPhi)
    (hsha2 : 1 ≤ shaDualPhi) :
    r = 0 ∧ shaPhi = 1 ∧ shaDualPhi = 1 := by
  rw [hselPhi, hselDualPhi] at hdescent
  have hprod : 2 ^ r * (shaPhi * shaDualPhi) = 1 := by
    have h4 : 2 ^ r * (shaPhi * shaDualPhi) * 4 = 1 * 4 := by
      rw [← hdescent]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h4
  obtain ⟨h2r, hsha⟩ := mul_eq_one.mp hprod
  obtain ⟨hs1, hs2⟩ := mul_eq_one.mp hsha
  have hr : r = 0 := by
    by_contra hne
    have h2 : 2 ≤ 2 ^ r :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hne)
    omega
  exact ⟨hr, hs1, hs2⟩

/-- The translation `x = X + 2` moves the rational `2`-torsion point to the origin:
`y² = x³ + x² − 12` iff `y² = X(X² + 7X + 16)` with `X = x − 2`, over every commutative ring. -/
theorem translate_model (R : Type*) [CommRing R] (x y : R) :
    y ^ 2 = x ^ 3 + x ^ 2 - 12 ↔
      y ^ 2 = (x - 2) * ((x - 2) ^ 2 + 7 * (x - 2) + 16) := by
  constructor <;> intro h <;> linear_combination h

/-- `C_{−1} : N² = −M⁴ + 7M²e² − 16e⁴` has no primitive solutions modulo `64`. -/
theorem phi_space_neg1_insoluble_mod64 :
    ∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      w ^ 2 ≠ -u ^ 4 + 7 * u ^ 2 * v ^ 2 - 16 * v ^ 4 := by
  have hT : ∀ u v : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      -u ^ 4 + 7 * u ^ 2 * v ^ 2 - 16 * v ^ 4 ∈
        ({6, 11, 14, 15, 22, 27, 28, 30, 31, 32, 38, 43, 46, 47, 48, 54, 59, 60, 62, 63} :
          Finset (ZMod 64)) := by
    decide +kernel
  have hS : ∀ w : ZMod 64,
      w ^ 2 ∉ ({6, 11, 14, 15, 22, 27, 28, 30, 31, 32, 38, 43, 46, 47, 48, 54, 59, 60, 62, 63} :
          Finset (ZMod 64)) := by
    decide +kernel
  intro u v w h heq
  exact hS w (heq ▸ hT u v h)

/-- `C_{−2} : N² = −2M⁴ + 7M²e² − 8e⁴` has no primitive solutions modulo `32`. -/
theorem phi_space_neg2_insoluble_mod32 :
    ∀ u v w : ZMod 32, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      w ^ 2 ≠ -2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 - 8 * v ^ 4 := by
  have hT : ∀ u v : ZMod 32, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
      -2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 - 8 * v ^ 4 ∈
        ({5, 8, 13, 14, 20, 21, 24, 26, 29, 30} : Finset (ZMod 32)) := by
    decide +kernel
  have hS : ∀ w : ZMod 32,
      w ^ 2 ∉ ({5, 8, 13, 14, 20, 21, 24, 26, 29, 30} : Finset (ZMod 32)) := by
    decide +kernel
  intro u v w h heq
  exact hS w (heq ▸ hT u v h)

/-- `C_{2} : N² = 2M⁴ + 7M²e² + 8e⁴` has no primitive solutions modulo `3`. -/
theorem phi_space_two_insoluble_mod3 :
    ∀ u v w : ZMod 3, (u ≠ 0 ∨ v ≠ 0) →
      w ^ 2 ≠ 2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 + 8 * v ^ 4 := by
  decide +kernel

end Rank

end EllipticCurve_y2_x3_x2_12
