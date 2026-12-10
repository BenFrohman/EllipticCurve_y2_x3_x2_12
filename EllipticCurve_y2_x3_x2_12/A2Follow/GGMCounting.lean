/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Generic-group lower bound: linear-trace COLLISION COUNTING only

This file proves the counting core of Shoup's argument, **not** the full adaptive generic-group
theorem:

* distinct linear forms `a s + b` over `ZMod p` collide on at most one secret `s`
  (`card_collisions_pair_le_one`);
* for a transcript of `q` linear forms, the set `BadSecrets` of secrets on which two distinct forms
  collide has at most `q * (q - 1)` elements (`card_BadSecrets_le`);
* arithmetic corollaries: if the collision probability `q (q - 1) / p` is at least `1/2` then
  `√(p/2) ≤ q` (`sqrt_query_bound`), and if moreover `2 ^ n ≤ p` then `2 ^ (n / 2 - 1) ≤ q`
  (`exp_query_bound`).

NOT proved here: the adaptive generic-group model with opaque handles and the simulation argument
(they are proved in `A2Follow/ShoupGGM.lean`, for Maurer's handle model).
The corollaries are about the counting hypothesis `1/2 ≤ q (q - 1) / p` only.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

namespace GGM

variable {p : ℕ} [Fact p.Prime]

/-- Two distinct linear forms `a s + b` agree on at most one secret `s`. -/
theorem card_collisions_pair_le_one (u v : ZMod p × ZMod p) (h : u ≠ v) :
    (Finset.univ.filter (fun s : ZMod p => u.1 * s + u.2 = v.1 * s + v.2)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro s hs t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
  by_cases h1 : u.1 = v.1
  · exfalso
    apply h
    have h2 : u.2 = v.2 := by
      rw [h1] at hs
      exact add_left_cancel hs
    exact Prod.ext h1 h2
  · have hne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr h1
    have e1 : (u.1 - v.1) * s = v.2 - u.2 := by linear_combination hs
    have e2 : (u.1 - v.1) * t = v.2 - u.2 := by linear_combination ht
    exact mul_left_cancel₀ hne (e1.trans e2.symm)

/-- Secrets on which two distinct forms of the transcript `L` collide. -/
def BadSecrets {q : ℕ} (L : Fin q → ZMod p × ZMod p) : Finset (ZMod p) :=
  open Classical in
  (Finset.univ.filter (fun ij : Fin q × Fin q => ij.1 ≠ ij.2 ∧ L ij.1 ≠ L ij.2)).biUnion
    (fun ij => Finset.univ.filter
      (fun s : ZMod p => (L ij.1).1 * s + (L ij.1).2 = (L ij.2).1 * s + (L ij.2).2))

/-- At most `q (q - 1)` bad secrets. -/
theorem card_BadSecrets_le {q : ℕ} (L : Fin q → ZMod p × ZMod p) :
    (BadSecrets L).card ≤ q * (q - 1) := by
  classical
  unfold BadSecrets
  set F := Finset.univ.filter (fun ij : Fin q × Fin q => ij.1 ≠ ij.2 ∧ L ij.1 ≠ L ij.2) with hF
  calc (F.biUnion (fun ij => Finset.univ.filter
          (fun s : ZMod p => (L ij.1).1 * s + (L ij.1).2 = (L ij.2).1 * s + (L ij.2).2))).card
      ≤ ∑ ij ∈ F, (Finset.univ.filter
          (fun s : ZMod p => (L ij.1).1 * s + (L ij.1).2 = (L ij.2).1 * s + (L ij.2).2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ ij ∈ F, 1 :=
        Finset.sum_le_sum (fun ij hij =>
          card_collisions_pair_le_one _ _ (Finset.mem_filter.mp hij).2.2)
    _ = F.card := by simp
    _ ≤ (Finset.univ : Finset (Fin q)).offDiag.card :=
        Finset.card_le_card (fun ij hij =>
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            (Finset.mem_filter.mp hij).2.1⟩)
    _ = q * (q - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

end GGM

/-- If `1/2 ≤ q (q - 1) / p` then `√(p/2) ≤ q` (counting hypothesis only). -/
theorem sqrt_query_bound (p q : ℕ) (hp : 0 < p)
    (h : (1 : ℝ) / 2 ≤ ((q * (q - 1) : ℕ) : ℝ) / p) : Real.sqrt ((p : ℝ) / 2) ≤ q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : 1 / 2 * (p : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := (le_div_iff₀ hp').mp h
  have h2 : ((q * (q - 1) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : q * (q - 1) ≤ q ^ 2 := by
      calc q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
        _ = q ^ 2 := (sq q).symm
    exact_mod_cast this
  have h3 : (p : ℝ) / 2 ≤ (q : ℝ) ^ 2 := by linarith
  calc Real.sqrt ((p : ℝ) / 2) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt h3
    _ = q := Real.sqrt_sq (Nat.cast_nonneg q)

/-- If `1/2 ≤ q (q - 1) / p` and `2 ^ n ≤ p` then `2 ^ (n / 2 - 1) ≤ q` (counting hypothesis only). -/
theorem exp_query_bound (n p q : ℕ) (hp : 0 < p) (hpn : 2 ^ n ≤ p)
    (h : (1 : ℝ) / 2 ≤ ((q * (q - 1) : ℕ) : ℝ) / p) : 2 ^ (n / 2 - 1) ≤ q := by
  have h1 : p ≤ 2 * (q * (q - 1)) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h1' : 1 / 2 * (p : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := (le_div_iff₀ hp').mp h
    have : (p : ℝ) ≤ 2 * ((q * (q - 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h2 : q * (q - 1) ≤ q ^ 2 := by
    calc q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
      _ = q ^ 2 := (sq q).symm
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hq : q = 0 := by omega
    subst hq
    omega
  by_cases hn : n < 2
  · have h0 : n / 2 - 1 = 0 := by omega
    rw [h0]
    simpa using hq1
  by_contra hlt
  push_neg at hlt
  have h3 : q ^ 2 < (2 ^ (n / 2 - 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h5 : 2 ^ (2 * (n / 2 - 1) + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 * (2 ^ (n / 2 - 1)) ^ 2 = 2 ^ (2 * (n / 2 - 1) + 1) := by ring
  have h7 : 2 ^ n < 2 ^ n :=
    calc 2 ^ n ≤ p := hpn
      _ ≤ 2 * (q * (q - 1)) := h1
      _ ≤ 2 * q ^ 2 := Nat.mul_le_mul_left 2 h2
      _ < 2 * (2 ^ (n / 2 - 1)) ^ 2 := by omega
      _ = 2 ^ (2 * (n / 2 - 1) + 1) := h6
      _ ≤ 2 ^ n := h5
  exact lt_irrefl _ h7

end EllipticCurve_y2_x3_x2_12.A2Follow
