/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.Bridge

/-!
# Conditional implication `(A2) ⇒ P ≠ NP` in the `TM2ComputableInPolyTime` setting

This module formalizes `A2_implies_P_ne_NP` on top of `TM2Bounds.lean`, `TM2Hyp.lean`,
`Complexity.lean`, and `Bridge.lean`, replacing the monolithic unproved `Hyp_machine_bridge`
packaging with a kernel-checked reduction from two explicit atomic `FinTM2` complexity hypotheses:

1. `Hyp_DL_verifier_in_NP`: there exists a sound and complete polynomial-time `FinTM2` verifier
   `V` (with polynomial witness-length exponent `c`) for discrete logarithm on
   `E : y² = x³ + x² − 12` over samplable curve families.
2. `Hyp_NP_witness_finder`: under `P = NP` (`PeqNP`), every polynomial-time `FinTM2` NP
   verifier `(V, c)` admits a polynomial-time `FinTM2` witness finder `f` (classical
   search-to-decision self-reduction).

Conjecture (A2) itself is kept as the explicit named `Prop` hypothesis `HardCurveGenerator`
(defined as `LiuPass.A2_faithful`). Neither `HardCurveGenerator` nor `PneNP` is proved
unconditionally.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing LiuPass
open scoped Classical

/-- **Conjecture (A2)** (`HardCurveGenerator`): there exists a polynomial-time samplable family
`I : ℕ → CurveInstance` of good primes and base points on `E : y² = x³ + x² − 12` whose point
generator is hard against all polynomial-time `FinTM2` adversaries (`LiuPass.A2_faithful`). -/
def HardCurveGenerator : Prop := A2_faithful

/-- `HardCurveGenerator` is the repository's `LiuPass.A2_faithful` conjecture. -/
theorem HardCurveGenerator_iff_A2_faithful :
    HardCurveGenerator ↔ A2_faithful := Iff.rfl

/-- The language accepted by a polynomial-time `FinTM2` verifier `V` with polynomial
witness-length exponent `c`. -/
def dlVerifierLang (V : List Bool → Bool) (c : ℕ) : Lang :=
  { x | ∃ w, w.length ≤ (x.length + 1) ^ c ∧ V (pairBits x w) = true }

/-- Any language defined by a polynomial-time `FinTM2` verifier `V` and polynomial
witness-length exponent `c` lies in `InNP`. -/
theorem dlVerifierLang_inNP (V : List Bool → Bool)
    (hV : Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool V))
    (c : ℕ) :
    InNP (dlVerifierLang V c) :=
  ⟨V, hV, c, fun _ => Iff.rfl⟩

/-- **Named structural complexity hypothesis.** Discrete-log verification on
`E : y² = x³ + x² − 12` is in `InNP` via a **sound and complete** polynomial-time `FinTM2`
verifier `V` (double-and-add on `E(𝔽_p)`):
* **Completeness**: every in-subgroup challenge `Q = k • Pₙ` (`k < ord Pₙ`) for a samplable
  family `I` has a witness `w` of length `≤ ((advInput I n Q).length + 1) ^ c` accepted by `V`.
* **Soundness**: every witness `w` accepted by `V` on `advInput I n Q` decodes via `decodeNat w`
  to a discrete logarithm of `Q` with respect to `Pₙ`.

This strengthens `Bridge.Hyp_DL_bit_decision_in_NP` by adding the witness-soundness condition
required to extract a genuine discrete-log inverter from an NP witness finder. -/
def Hyp_DL_verifier_in_NP : Prop :=
  ∃ V : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool V) ∧
    ∃ c : ℕ,
      (∀ (I : ℕ → CurveInstance), Samplable I →
        ∀ n (Q : (curveFamily I).G n),
          (∃ k, k < (curveFamily I).ord n ∧ (curveFamily I).gen n k = Q) →
            ∃ w : List Bool,
              w.length ≤ ((advInput I n Q).length + 1) ^ c ∧
              V (pairBits (advInput I n Q) w) = true) ∧
      (∀ (I : ℕ → CurveInstance), Samplable I →
        ∀ n (Q : (curveFamily I).G n) (w : List Bool),
          V (pairBits (advInput I n Q) w) = true →
            (curveFamily I).gen n (decodeNat w) = Q)

/-- **Named structural complexity hypothesis.** Under `P = NP` (`PeqNP`), every polynomial-time
`FinTM2` NP verifier `(V, c)` admits a polynomial-time `FinTM2` witness finder `f`
(bit-by-bit search-to-decision self-reduction): whenever `x` has a `V`-accepted witness within
the length bound `(x.length + 1) ^ c`, `f x` is itself a `V`-accepted witness within that
length bound.

Unlike `Bridge.Hyp_NP_search_self_reduces`, the verifier `V` is fixed outside the quantifier on
`x`, so returned witnesses are guaranteed to satisfy the original verifier `V`. -/
def Hyp_NP_witness_finder : Prop :=
  PeqNP →
    ∀ (V : List Bool → Bool),
      Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool V) →
      ∀ c : ℕ,
        ∃ f : List Bool → List Bool,
          Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) ∧
          ∀ x : List Bool,
            (∃ w : List Bool, w.length ≤ (x.length + 1) ^ c ∧ V (pairBits x w) = true) →
              (f x).length ≤ (x.length + 1) ^ c ∧ V (pairBits x (f x)) = true

/-- The sound-and-complete verifier hypothesis implies `Bridge.Hyp_DL_bit_decision_in_NP`. -/
theorem Hyp_DL_bit_decision_in_NP_of_verifier (hDL : Hyp_DL_verifier_in_NP) :
    Hyp_DL_bit_decision_in_NP := by
  rcases hDL with ⟨V, hV, c, hComp, _⟩
  exact ⟨dlVerifierLang V c, dlVerifierLang_inNP V hV c, hComp⟩

/-- The fixed-verifier witness-finder hypothesis implies `Bridge.Hyp_NP_search_self_reduces`. -/
theorem Hyp_NP_search_self_reduces_of_witness_finder (hSearch : Hyp_NP_witness_finder) :
    Hyp_NP_search_self_reduces := by
  intro hPeq L hL
  rcases hL with ⟨V, hV, c, hspec⟩
  rcases hSearch hPeq V hV c with ⟨f, hf, hvalid⟩
  refine ⟨f, hf, fun x hx => ?_⟩
  have hw := hvalid x ((hspec x).1 hx)
  exact ⟨V, hV, c, hw.2, hw.1⟩

/-- If an adversary `A` inverts every `k < F.ord n`, then its inversion success at `n` is `1`. -/
lemma invSucc_eq_one_of_forall_inv (F : GenFamily) (A : Adv F) (n : ℕ)
    (h : ∀ k < F.ord n, F.gen n (A n (F.gen n k)) = F.gen n k) :
    invSucc F A n = 1 := by
  unfold invSucc
  have hfilt :
      (Finset.range (F.ord n)).filter (fun k => F.gen n (A n (F.gen n k)) = F.gen n k) =
        Finset.range (F.ord n) := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact h k (Finset.mem_range.mp hk)
  rw [hfilt, Finset.card_range]
  have hpos : (0 : ℚ) < (F.ord n : ℚ) := by
    exact_mod_cast F.ord_pos n
  exact div_self (ne_of_gt hpos)

/-- Under `Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`, `P = NP` yields a perfect
polynomial-time discrete-log inverter on every samplable curve family. -/
theorem perfect_poly_inverter_of_PeqNP
    (hDL : Hyp_DL_verifier_in_NP)
    (hSearch : Hyp_NP_witness_finder) :
    PeqNP → PerfectPolyInverter := by
  intro hPeq I hS
  rcases hDL with ⟨V, hV, c, hComp, hSound⟩
  rcases hSearch hPeq V hV c with ⟨f, hf, hvalid⟩
  refine ⟨fun n Q => decodeNat (f (advInput I n Q)), ⟨f, hf, fun _ _ => rfl⟩, fun n => ?_⟩
  apply invSucc_eq_one_of_forall_inv
  intro k hk
  set Q := (curveFamily I).gen n k
  have hex : ∃ w : List Bool,
      w.length ≤ ((advInput I n Q).length + 1) ^ c ∧
      V (pairBits (advInput I n Q) w) = true :=
    hComp I hS n Q ⟨k, hk, rfl⟩
  have hacc : V (pairBits (advInput I n Q) (f (advInput I n Q))) = true :=
    (hvalid (advInput I n Q) hex).2
  exact hSound I hS n Q (f (advInput I n Q)) hacc

/-- Contrapositive form: under `Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`,
`P = NP` refutes Conjecture (A2) (`HardCurveGenerator`). -/
theorem PeqNP_implies_not_HardCurveGenerator
    (hDL : Hyp_DL_verifier_in_NP)
    (hSearch : Hyp_NP_witness_finder) :
    PeqNP → ¬ HardCurveGenerator := by
  intro hPeq hA2
  exact not_A2_of_perfect_poly_inverter
    (perfect_poly_inverter_of_PeqNP hDL hSearch hPeq) hA2

/-- **Main implication (`A2_implies_P_ne_NP`).**
In the `TM2ComputableInPolyTime` setting, Conjecture (A2) (`HardCurveGenerator`) implies
`P ≠ NP` (`PneNP`), conditional on the two explicit structural `FinTM2` complexity hypotheses
`Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`.

All three hypotheses (`Hyp_DL_verifier_in_NP`, `Hyp_NP_witness_finder`, `HardCurveGenerator`)
are explicit named `Prop`s. Neither `HardCurveGenerator` nor `PneNP` is proved unconditionally. -/
theorem A2_implies_P_ne_NP
    (hDL : Hyp_DL_verifier_in_NP)
    (hSearch : Hyp_NP_witness_finder) :
    HardCurveGenerator → PneNP := by
  intro hA2 hPeq
  exact PeqNP_implies_not_HardCurveGenerator hDL hSearch hPeq hA2

/-- Equivalent formulation directly in terms of `LiuPass.A2_faithful`. -/
theorem A2_faithful_implies_P_ne_NP
    (hDL : Hyp_DL_verifier_in_NP)
    (hSearch : Hyp_NP_witness_finder) :
    A2_faithful → PneNP :=
  A2_implies_P_ne_NP hDL hSearch

end EllipticCurve_y2_x3_x2_12.A2Follow
