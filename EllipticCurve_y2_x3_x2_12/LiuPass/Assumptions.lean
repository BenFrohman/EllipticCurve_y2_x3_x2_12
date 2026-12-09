/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ZMod.Basic
import EllipticCurve_y2_x3_x2_12.LiuPass.Curve

/-!
# The two named assumptions of the Liu–Pass-style bridge

* **(A1) closure under reduction mod `ord Pₙ`.** Proved here for two concrete, non-trivial
  classes on every generation family: the *blind* adversaries (output independent of the input
  point, `blindAdv`) and the *output-bounded* adversaries (`boundedAdv b`). (The class of all
  adversaries, `allAdv`, satisfies it trivially.)
* **(A2) average-case hardness of `minDesc`.** For an efficiency class such as probabilistic
  polynomial time this is not proved, and cannot be proved here: it would make the point
  generator one-way, i.e. it would exhibit a one-way function, which implies `P ≠ NP`. It stays a
  named hypothesis (`MinDescHard C`). What is proved: (A2) is not vacuous in either direction. It
  fails for the class of all adversaries (`not_minDescHard_allAdv`, in `Framework.lean`), and it
  holds for the blind class on every family whose base-point orders grow super-polynomially
  (`minDescHard_blindAdv`); such families exist (`superPoly_cyclicFamily`).

Also here: the curve form of the bridge for an arbitrary downward-closed hardness notion
(`liuPass_curve_hard_iff`), the curve form of non-vacuity (`allAdv_curve_nonvacuous`), and the
rewriting of the success probabilities as `Set.ncard` fractions with `sInf` as the minimal
description (`invSucc_eq_ncard`, `descSucc_eq_ncard`), used by `Semantics.lean`.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open scoped Classical

noncomputable section

/-! ### (A1) for concrete classes -/

/-- Blind adversaries: the output does not depend on the input point. -/
def blindAdv (F : GenFamily) : AdvClass F where
  mem A := ∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n
  closed_reduce A := by
    rintro ⟨g, hg⟩
    exact ⟨fun n => g n % F.ord n, fun n Q => by simp only [reduce, hg]⟩

/-- Output-bounded adversaries: `A n Q ≤ b n` for a fixed bound `b`. -/
def boundedAdv (F : GenFamily) (b : ℕ → ℕ) : AdvClass F where
  mem A := ∀ n Q, A n Q ≤ b n
  closed_reduce A hA n Q := (Nat.mod_le _ _).trans (hA n Q)

/-- (A1) for blind adversaries. -/
theorem blind_closed_reduce (F : GenFamily) (A : Adv F) :
    (∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n) →
      ∃ g : ℕ → ℕ, ∀ n Q, A n Q % addOrderOf (F.P n) = g n :=
  (blindAdv F).closed_reduce A

/-- (A1) for output-bounded adversaries. -/
theorem bounded_closed_reduce (F : GenFamily) (b : ℕ → ℕ) (A : Adv F) :
    (∀ n Q, A n Q ≤ b n) → ∀ n Q, A n Q % addOrderOf (F.P n) ≤ b n :=
  (boundedAdv F b).closed_reduce A

/-! ### (A2) for blind adversaries on super-polynomial families -/

variable {F : GenFamily}

/-- A blind adversary outputs the minimal description of at most one sample. -/
lemma descSucc_blind_le (A : Adv F) (g : ℕ → ℕ) (hg : ∀ n Q, A n Q = g n) (n : ℕ) :
    descSucc F A n ≤ 1 / (F.ord n : ℚ) := by
  unfold descSucc
  have hcard : ((Finset.range (F.ord n)).filter
      (fun k => A n (F.gen n k) = F.minDesc n (F.gen n k))).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    rw [hg, minDesc_gen (Finset.mem_range.1 ha1)] at ha2
    rw [hg, minDesc_gen (Finset.mem_range.1 hb1)] at hb2
    exact ha2.symm.trans hb2
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- The base-point orders grow faster than every polynomial. -/
def SuperPoly (F : GenFamily) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((n : ℚ) + 1) ^ c ≤ (F.ord n : ℚ)

/-- (A2) holds for the blind class on every super-polynomial family, and the bridge then makes
the generator one-way against blind adversaries. -/
theorem minDescHard_blindAdv (h : SuperPoly F) :
    MinDescHard (blindAdv F) ∧ OneWay (blindAdv F) := by
  have hA2 : MinDescHard (blindAdv F) := by
    rintro B ⟨g, hg⟩ c
    obtain ⟨N, hN⟩ := h c
    refine ⟨N, fun n hn => (descSucc_blind_le B g hg n).trans ?_⟩
    have hpos : (0 : ℚ) < ((n : ℚ) + 1) ^ c := by positivity
    exact one_div_le_one_div_of_le hpos (hN n hn)
  exact ⟨hA2, (oneWay_iff_minDescHard _).2 hA2⟩

/-- A super-polynomial family: `G n = ℤ/(n+1)ⁿ`, `P n = 1`. -/
def cyclicFamily : GenFamily where
  G n := ZMod ((n + 1) ^ n)
  grp _ := inferInstance
  P _ := 1
  finOrd n := by
    haveI : NeZero ((n + 1) ^ n) := ⟨pow_ne_zero _ (Nat.succ_ne_zero n)⟩
    exact isOfFinAddOrder_of_finite _

lemma cyclicFamily_ord (n : ℕ) : cyclicFamily.ord n = (n + 1) ^ n :=
  ZMod.addOrderOf_one _

/-- Super-polynomial families exist, so `minDescHard_blindAdv` is not vacuous. -/
theorem superPoly_cyclicFamily : SuperPoly cyclicFamily := by
  intro c
  refine ⟨c, fun n hn => ?_⟩
  rw [cyclicFamily_ord]
  push_cast
  have h1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by
    have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
    linarith
  exact pow_le_pow_right₀ h1 hn

/-! ### The bridge on the curve, for every downward-closed hardness notion -/

/-- **Liu–Pass-style bridge on `E`, general form.** -/
theorem liuPass_curve_hard_iff (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I))
    (Hard : (ℕ → ℚ) → Prop) (hHard : DownwardClosed Hard) :
    (∀ A, C.mem A → Hard (invSucc (curveFamily I) A)) ↔
      (∀ B, C.mem B → Hard (descSucc (curveFamily I) B)) :=
  hard_iff C Hard hHard

/-- Non-vacuity on the curve: against all adversaries the generator is not one-way and (A2)
fails. -/
theorem allAdv_curve_nonvacuous (I : ℕ → CurveInstance) :
    ¬ OneWay (allAdv (curveFamily I)) ∧ ¬ MinDescHard (allAdv (curveFamily I)) :=
  ⟨not_oneWay_allAdv_curve I, not_minDescHard_allAdv⟩

/-! ### Success probabilities as `Set.ncard` fractions (used by `Semantics.lean`) -/

lemma minDesc_gen_eq_sInf (n k : ℕ) :
    F.minDesc n (F.gen n k) = sInf {m | F.gen n m = F.gen n k} := by
  have hex : ∃ m, F.gen n m = F.gen n k := ⟨k, rfl⟩
  apply le_antisymm
  · have hmem : sInf {m | F.gen n m = F.gen n k} ∈ {m | F.gen n m = F.gen n k} :=
      Nat.sInf_mem hex
    unfold GenFamily.minDesc
    rw [dif_pos hex]
    exact Nat.find_min' hex hmem
  · unfold GenFamily.minDesc
    rw [dif_pos hex]
    exact Nat.sInf_le (Nat.find_spec hex)

lemma invSucc_eq_ncard (A : Adv F) :
    invSucc F A = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ (A n (k • F.P n)) • F.P n = k • F.P n}.ncard : ℚ) /
        (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold invSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3
  ext k
  simp [GenFamily.gen]

lemma descSucc_eq_ncard (B : Adv F) :
    descSucc F B = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ B n (k • F.P n) = sInf {m | m • F.P n = k • F.P n}}.ncard
        : ℚ) / (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold descSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3
  ext k
  simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq,
    minDesc_gen_eq_sInf]
  rfl

end

end LiuPass

end EllipticCurve_y2_x3_x2_12
