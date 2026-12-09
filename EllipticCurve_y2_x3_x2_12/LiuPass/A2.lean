/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import EllipticCurve_y2_x3_x2_12.LiuPass.Curve

/-!
# Assumption (A2) stated over polynomial-time Turing machines

This file *states* (A2); it does not prove it. (A2) is this repository's own framework
assumption, introduced in `LiuPass/Framework.lean` as `MinDescHard C`: every adversary in the
class `C` has negligible description success `descSucc`. Here `C` is instantiated with an
explicit efficiency class:

* an adversary is a deterministic, uniform Turing machine (Mathlib's `FinTM2`) running in
  time polynomial in its input length (`Turing.TM2ComputableInPolyTime`);
* its input is `1ⁿ 0 · ⟨pₙ⟩ · ⟨Pₙ⟩ · ⟨Q⟩` (security parameter in unary, then the public
  parameters and the challenge point, in a self-delimiting binary code);
* its output bit string is read as a binary natural number (`Computability.decodeNat`);
* `polyClass` is the least class containing these adversaries that satisfies (A1)
  (closure under reduction of outputs modulo `ord Pₙ`).

`A2_for I` is (A2) for the family `I`. `A2_faithful` asks for *some* family whose public
parameters are computable in polynomial time from `1ⁿ` and for which (A2) holds. It is a stated
hypothesis, not a theorem: it is not proved and is open.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open Computability Turing

/-- Bit strings encoded as themselves over the alphabet `Bool`. -/
def finEncodingListBool : FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstanceAs (Fintype Bool)

/-- Self-delimiting binary code of a natural number: every bit doubled, then `10`. -/
def sdNat (m : ℕ) : List Bool := (encodeNat m).flatMap (fun b => [b, b]) ++ [true, false]

/-- Binary code of a point of `E(𝔽_p)`: `0` for infinity, `1 ⟨x⟩ ⟨y⟩` otherwise. -/
def encPoint {p : ℕ} [Fact p.Prime] (Q : (E (ZMod p)).toAffine.Point) : List Bool :=
  match pointCoords Q with
  | none => [false]
  | some (x, y) => true :: (sdNat x.val ++ sdNat y.val)

/-- The adversary's input at security parameter `n` on challenge `Q`:
`1ⁿ 0 ⟨pₙ⟩ ⟨Pₙ⟩ ⟨Q⟩`. -/
def advInput (I : ℕ → CurveInstance) (n : ℕ) (Q : (curveFamily I).G n) : List Bool :=
  List.replicate n true ++ false ::
    (sdNat (I n).p ++ encPoint (p := (I n).p) (I n).P ++ encPoint (p := (I n).p) Q)

/-- `A` is computed by one polynomial-time Turing machine, uniformly in `n`. -/
def PolyTimeAdv (I : ℕ → CurveInstance) (A : Adv (curveFamily I)) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) ∧
    ∀ n Q, A n Q = decodeNat (f (advInput I n Q))

lemma reduce_reduce {F : GenFamily} (A : Adv F) : reduce F (reduce F A) = reduce F A := by
  funext n Q
  show A n Q % F.ord n % F.ord n = A n Q % F.ord n
  exact Nat.mod_mod _ _

/-- The least (A1)-closed class containing the polynomial-time adversaries. -/
def polyClass (I : ℕ → CurveInstance) : AdvClass (curveFamily I) where
  mem B := ∃ A, PolyTimeAdv I A ∧ (B = A ∨ B = reduce _ A)
  closed_reduce := by
    rintro B ⟨A, hA, hB⟩
    rcases hB with hB | hB
    · exact ⟨A, hA, Or.inr (by rw [hB])⟩
    · exact ⟨A, hA, Or.inr (by rw [hB, reduce_reduce])⟩

/-- **(A2) for the family `I`**, with `𝒞 = polyClass I`: every member has negligible
description success (uniform `k < ord Pₙ`, asymptotic in `n`). -/
def A2_for (I : ℕ → CurveInstance) : Prop := MinDescHard (polyClass I)

/-- The public parameters `(pₙ, Pₙ)` are computable from `1ⁿ` in polynomial time. -/
def Samplable (I : ℕ → CurveInstance) : Prop :=
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool g) ∧
    ∀ n, g (List.replicate n true) = sdNat (I n).p ++ encPoint (p := (I n).p) (I n).P

/-- **`A2_faithful`**: some polynomial-time samplable family of good primes and base points on
`E : y² = x³ + x² − 12` satisfies (A2) against polynomial-time adversaries. -/
def A2_faithful : Prop := ∃ I : ℕ → CurveInstance, Samplable I ∧ A2_for I

/-- Strategy 1 (bridge + A1): (A2) for `I` is *exactly* one-wayness against polynomial-time
adversaries, so the bridge moves the goal and cannot close it. -/
theorem A2_for_iff_oneWay_poly (I : ℕ → CurveInstance) :
    A2_for I ↔ ∀ A, PolyTimeAdv I A → Negligible (invSucc (curveFamily I) A) := by
  constructor
  · intro h A hA
    have hfun : invSucc (curveFamily I) A = descSucc (curveFamily I) (reduce _ A) :=
      funext (invSucc_eq_descSucc_reduce A)
    rw [hfun]
    exact h _ ⟨A, hA, Or.inr rfl⟩
  · rintro h B ⟨A, hA, rfl | rfl⟩
    · exact negligible_downwardClosed _ _ (descSucc_le_invSucc _) (h _ hA)
    · have hfun : invSucc (curveFamily I) A = descSucc (curveFamily I) (reduce _ A) :=
        funext (invSucc_eq_descSucc_reduce A)
      rw [← hfun]
      exact h A hA

theorem A2_for_iff_oneWay (I : ℕ → CurveInstance) : A2_for I ↔ OneWay (polyClass I) :=
  (liuPass_style_equivalence I _).symm

/-- The exact open goal left by every strategy tried: `A2_faithful` unfolds to a lower bound
against *every* polynomial-time Turing machine. -/
theorem A2_faithful_iff_core : A2_faithful ↔ ∃ I : ℕ → CurveInstance, Samplable I ∧
    ∀ f : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        invSucc (curveFamily I) (fun m Q => decodeNat (f (advInput I m Q))) n ≤
          1 / ((n : ℚ) + 1) ^ c := by
  unfold A2_faithful
  refine exists_congr fun I => and_congr_right fun _ => ?_
  rw [A2_for_iff_oneWay_poly]
  constructor
  · intro h f hf
    exact h _ ⟨f, hf, fun _ _ => rfl⟩
  · rintro h A ⟨f, hf, hA⟩
    have hAf : A = fun m Q => decodeNat (f (advInput I m Q)) :=
      funext fun m => funext fun Q => hA m Q
    subst hAf
    exact h f hf

theorem oneWay_of_A2_faithful (h : A2_faithful) :
    ∃ I : ℕ → CurveInstance, Samplable I ∧ OneWay (polyClass I) := by
  obtain ⟨I, hs, hI⟩ := h
  exact ⟨I, hs, (A2_for_iff_oneWay I).1 hI⟩

end LiuPass

end EllipticCurve_y2_x3_x2_12
