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

/-!
# Local obstruction for the dual Selmer space C'_3

The homogeneous space C'_3 : w² = 3u⁴ - 14u²v² - 5v⁴ has no primitive solutions modulo 64.
This is the local obstruction at 2 for the coset d₁ = 3.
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

end Rank

end EllipticCurve_y2_x3_x2_12
