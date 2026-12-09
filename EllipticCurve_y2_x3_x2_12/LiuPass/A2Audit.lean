/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.LiuPass.ZeroMachine

/-!
# Faithfulness audit for `A2_faithful` (no loophole makes it trivially true)

* `polyClass` is non-empty: it contains the constant adversary `Q ↦ 0` (a real `FinTM2`).
* The measure is a genuine probability: the constant adversary succeeds with probability
  exactly `1 / ord Pₙ` (`descSucc_zero`).
* Hence (A2) forces `1 / ord Pₙ` to be negligible (`A2_for_negligible_inv_ord`), and (A2)
  is **false** for every family of bounded order (`not_A2_for_of_bounded`), in particular for
  the constant family `p = 7`, `P = (2, 0)` (`not_A2_for_seven`). So neither a constant
  generator nor a finite range of `n` can make (A2) hold vacuously.
* Unbounded adversaries already break it (`not_minDescHard_allAdv`, in `Framework.lean`).
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open Computability Turing

theorem zero_mem_polyClass (I : ℕ → CurveInstance) : (polyClass I).mem (fun _ _ => 0) :=
  ⟨fun _ _ => 0, ⟨fun _ => [], ⟨zeroComputer⟩, fun _ _ => decodeNat_nil.symm⟩, Or.inl rfl⟩

theorem polyClass_nonempty (I : ℕ → CurveInstance) : ∃ B, (polyClass I).mem B :=
  ⟨_, zero_mem_polyClass I⟩

/-- The constant-`0` adversary outputs the minimal description with probability `1 / ord`. -/
theorem descSucc_zero (F : GenFamily) (n : ℕ) :
    descSucc F (fun _ _ => 0) n = 1 / (F.ord n : ℚ) := by
  have hcongr : (Finset.range (F.ord n)).filter
        (fun k => (fun (m : ℕ) (_ : F.G m) => (0 : ℕ)) n (F.gen n k) = F.minDesc n (F.gen n k)) =
      (Finset.range (F.ord n)).filter (fun k => k = 0) := by
    apply Finset.filter_congr
    intro k hk
    show 0 = F.minDesc n (F.gen n k) ↔ k = 0
    rw [minDesc_gen (Finset.mem_range.1 hk)]
    exact eq_comm
  unfold descSucc
  rw [hcongr, Finset.filter_eq', if_pos (Finset.mem_range.2 (F.ord_pos n)),
    Finset.card_singleton, Nat.cast_one]

theorem A2_for_negligible_inv_ord (I : ℕ → CurveInstance) (h : A2_for I) :
    Negligible (fun n => 1 / ((curveFamily I).ord n : ℚ)) := by
  have h0 := h _ (zero_mem_polyClass I)
  have hfun : descSucc (curveFamily I) (fun _ _ => 0) =
      fun n => 1 / ((curveFamily I).ord n : ℚ) := funext (descSucc_zero _)
  rw [hfun] at h0
  exact h0

/-- (A2) fails for every family whose base points have bounded order. -/
theorem not_A2_for_of_bounded (I : ℕ → CurveInstance) (M : ℕ)
    (hM : ∀ n, (curveFamily I).ord n ≤ M) : ¬ A2_for I := by
  intro h
  obtain ⟨N, hN⟩ := A2_for_negligible_inv_ord I h 1
  have h1 := hN (N + M + 1) (by omega)
  simp only [pow_one] at h1
  have hpos : (0 : ℚ) < ((curveFamily I).ord (N + M + 1) : ℚ) := by
    exact_mod_cast (curveFamily I).ord_pos _
  have hle : ((curveFamily I).ord (N + M + 1) : ℚ) ≤ M := by exact_mod_cast hM _
  have hpos' : (0 : ℚ) < ((N + M + 1 : ℕ) : ℚ) + 1 := by positivity
  rw [one_div_le_one_div hpos hpos'] at h1
  push_cast at h1
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  linarith

/-- `7` is prime (local instance, so nothing elsewhere picks it up). -/
local instance fact_prime_seven_audit : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem ord_seven (n : ℕ) : (curveFamily fun _ => instanceSeven).ord n = 2 :=
  addOrderOf_T₂ (F := ZMod 7) (by decide)

/-- The constant family `p = 7`, `P = (2, 0)` does not satisfy (A2). -/
theorem not_A2_for_seven : ¬ A2_for (fun _ => instanceSeven) :=
  not_A2_for_of_bounded _ 2 fun n => (ord_seven n).le

end LiuPass

end EllipticCurve_y2_x3_x2_12
