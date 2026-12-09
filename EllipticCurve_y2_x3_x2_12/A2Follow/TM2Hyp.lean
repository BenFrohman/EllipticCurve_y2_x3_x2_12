/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.TM2Bounds
import EllipticCurve_y2_x3_x2_12.A2Follow.BitAdequacy

/-!
# The polynomial-time distinguisher, with the two machine facts as NAMED HYPOTHESES

`PolyTimeComp` and `PolyTimeSelfEq` are ordinary `Prop`s (never axioms, never `sorry`). They are
the two machine-level facts that are **not** proved in this development:

* `PolyTimeComp`: sequential composition of `TM2ComputableInPolyTime` machines. In the pinned
  Mathlib there is no such theorem (the file `Mathlib/Computability/TMComputable.lean` only contains a
  comment that composition could be built by a machine with one tape per tape of the composed
  machines). Stated here with `FinEncoding`s, exactly as the structure
  `TM2ComputableInPolyTime` requires.
* `PolyTimeSelfEq`: the duplicate-and-compare gadget `w ↦ decide (h w = w)`.

Plausibility (neither is vacuous): `PolyTimeComp` is a standard fact for multi-tape machines with
polynomial bounds; `TM2Bounds.lean` proves the arithmetic of its time bound
(`poly_comp_eval_bound`) and instantiates the conclusion shape (`id_smoke_test_comp`), and
`PolyTimeSelfEq` is inhabited on `h = id` by a real machine (`id_smoke_test_self_eq`). A doubt:
`PolyTimeSelfEq` quantifies over all polynomial-time `h`; only the instances actually used need hold.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing

/-- **Named hypothesis.** Sequential composition of polynomial-time TM2 machines. -/
def PolyTimeComp : Prop :=
  ∀ {α β γ : Type} (ea : FinEncoding α) (eb : FinEncoding β) (ec : FinEncoding γ)
    (f : α → β) (g : β → γ),
    Nonempty (TM2ComputableInPolyTime ea eb f) →
    Nonempty (TM2ComputableInPolyTime eb ec g) →
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f))

/-- **Named hypothesis.** The duplicate-and-compare gadget. -/
def PolyTimeSelfEq : Prop :=
  ∀ h : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool h) →
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun w => decide (h w = w)))

/-- Conditional on `PolyTimeComp` and `PolyTimeSelfEq`: `D y := decide (G (f y) = y)` is
polynomial-time computable in Mathlib's TM2 model. -/
theorem distinguisher_is_polytime (hcomp : PolyTimeComp) (hself : PolyTimeSelfEq)
    (G f : List Bool → List Bool)
    (hG : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool G))
    (hf : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool f)) :
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun y => decide (G (f y) = y))) :=
  hself (G ∘ f) (hcomp LiuPass.finEncodingListBool LiuPass.finEncodingListBool
    LiuPass.finEncodingListBool f G hf hG)

/-- **End-to-end reduction (conditional on `PolyTimeComp` and `PolyTimeSelfEq`).** If `G_tm`, `f_tm`
are polynomial-time machines implementing `G_bits`, `f_bits` on codewords (the adequacy hypotheses
`ImplementsOnBits`), and `f_bits` inverts `G_bits` on its image with probability at least `ε`, then
there is a polynomial-time machine `D` that accepts an encoded `y` exactly when
`G_bits (f_bits y) = y`, in particular on every encoded `G_bits x` with `f_bits` succeeding, and
whose counting advantage is at least `ε - 2^n / 2^m`. -/
theorem full_prg_distinguisher_reduction (hcomp : PolyTimeComp) (hself : PolyTimeSelfEq)
    {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m)
    {G_tm f_tm : List Bool → List Bool} {G_bits : Bits n → Bits m} {f_bits : Bits m → Bits n}
    (hGi : ImplementsOnBits Cₙ Cₘ G_tm G_bits) (hfi : ImplementsOnBits Cₘ Cₙ f_tm f_bits)
    (hG_poly : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool G_tm))
    (hf_poly : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool f_tm))
    (ε : ℚ)
    (h_img_succ : ε ≤
      ((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
        (2 ^ n : ℚ)) :
    ∃ D : List Bool → Bool,
      Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool D) ∧
      (∀ y : Bits m, D (Cₘ.encode y) = true ↔ G_bits (f_bits y) = y) ∧
      ε - (2 ^ n : ℚ) / (2 ^ m : ℚ) ≤
        (((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
          (2 ^ n : ℚ)) -
        (((Finset.univ.filter (fun y : Bits m => G_bits (f_bits y) = y)).card : ℚ) /
          (2 ^ m : ℚ)) :=
  ⟨fun y => decide (G_tm (f_tm y) = y),
    distinguisher_is_polytime hcomp hself G_tm f_tm hG_poly hf_poly,
    fun y => distinguisher_matches_bits Cₙ Cₘ hGi hfi y,
    inverter_gives_distinguisher_advantage G_bits f_bits ε h_img_succ⟩

end EllipticCurve_y2_x3_x2_12.A2Follow
