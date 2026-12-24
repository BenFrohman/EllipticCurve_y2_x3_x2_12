/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.Computability.Encoding
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import EllipticCurve_y2_x3_x2_12.A2FollowupSemantics
import EllipticCurve_y2_x3_x2_12.A2Follow.Implications

/-!
# Truth Gate lock for the conditional implication \`A2_implies_P_ne_NP\`

\`A2Follow/Implications.lean\` proves the **conditional** implication

    Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder → HardCurveGenerator → PneNP

(\`A2_implies_P_ne_NP\`). All three hypotheses are explicit named \`Prop\`s and none is proved.
Neither Conjecture A2 (\`HardCurveGenerator\` = \`LiuPass.A2_faithful\`) nor \`PneNP\` is proved
unconditionally.

This file locks that conditional statement. The paper side is transcribed independently, from
the paper's own informal description of the implication, inside \`Paper\` below (reusing the
follow-up paper transcription namespace \`A2FollowupSemantics.Paper\` for the curve, families,
samplability and Conjecture A2). It never refers to \`formal_claim_a2pnp\` or to the repository
definitions \`Hyp_DL_verifier_in_NP\`, \`Hyp_NP_witness_finder\`, \`HardCurveGenerator\`,
\`PneNP\`, \`PeqNP\`, \`InP\`, \`InNP\` or \`pairBits\`.
-/

namespace EllipticCurve_y2_x3_x2_12.A2ImplicationsSemantics

open Computability Turing WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

-- BEGIN PAPER TRANSCRIPTION
namespace Paper

noncomputable section

open EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper

/-- Output encoding of a Boolean answer (Mathlib \`finEncodingBoolBool\`). -/
def boolOutEnc : FinEncoding Bool := finEncodingBoolBool

/-- Self-delimiting pairing of an input with a witness. -/
def pair (x w : List Bool) : List Bool := sd x.length ++ x ++ w

/-- **Hypothesis (paper side): sound and complete poly-time DL verifier.** There is a
polynomial-time \`FinTM2\` verifier \`V\` and an exponent \`c\` such that, for every samplable
family, every in-subgroup challenge \`Q = k • Pₙ\` has an accepted witness of length at most
\`(|input| + 1) ^ c\`, and every accepted witness decodes to a discrete logarithm of \`Q\`. -/
def dlVerifierHyp : Prop :=
  ∃ V : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolOutEnc V) ∧
    ∃ c : ℕ,
      (∀ (F : ℕ → Inst), Samp F →
        ∀ n (Q : Pts F n),
          (∃ k, k < (F n).ord ∧
            (letI : Fact (F n).p.Prime := ⟨(F n).prime⟩; k • (F n).pt = Q)) →
            ∃ w : List Bool,
              w.length ≤ ((inp F n Q).length + 1) ^ c ∧
              V (pair (inp F n Q) w) = true) ∧
      (∀ (F : ℕ → Inst), Samp F →
        ∀ n (Q : Pts F n) (w : List Bool),
          V (pair (inp F n Q) w) = true →
            (letI : Fact (F n).p.Prime := ⟨(F n).prime⟩; decodeNat w • (F n).pt = Q))

/-- A language over bit strings. -/
abbrev LangP := Set (List Bool)

/-- \(\mathrm{P}\) (paper side): languages decided by one polynomial-time \`FinTM2\`. -/
def inP (L : LangP) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolOutEnc f) ∧
    ∀ x, x ∈ L ↔ f x = true

/-- \(\mathrm{NP}\) (paper side): languages with a polynomial-time \`FinTM2\` verifier and a
polynomial witness-length bound, over the pairing \`pair\`. -/
def inNP (L : LangP) : Prop :=
  ∃ V : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolOutEnc V) ∧
    ∃ c : ℕ, ∀ x, x ∈ L ↔ ∃ w, w.length ≤ (x.length + 1) ^ c ∧ V (pair x w) = true

/-- \(\mathrm{P} = \mathrm{NP}\) (paper side). -/
def peqNP : Prop := ∀ L : LangP, inNP L → inP L

/-- \(\mathrm{P} \neq \mathrm{NP}\) (paper side). -/
def pneNP : Prop := ¬ peqNP

/-- **Hypothesis (paper side): NP witness finder under \(\mathrm{P} = \mathrm{NP}\).** If
\(\mathrm{P} = \mathrm{NP}\), then for every polynomial-time \`FinTM2\` verifier \`V\` and every
exponent \`c\` there is a polynomial-time \`FinTM2\` finder \`f\` which, whenever \`x\` has an
accepted witness within the length bound, returns an accepted witness within that bound. -/
def witnessFinderHyp : Prop :=
  peqNP →
    ∀ (V : List Bool → Bool),
      Nonempty (TM2ComputableInPolyTime boolEnc boolOutEnc V) →
      ∀ c : ℕ,
        ∃ f : List Bool → List Bool,
          Nonempty (TM2ComputableInPolyTime boolEnc boolEnc f) ∧
          ∀ x : List Bool,
            (∃ w : List Bool, w.length ≤ (x.length + 1) ^ c ∧ V (pair x w) = true) →
              (f x).length ≤ (x.length + 1) ^ c ∧ V (pair x (f x)) = true

end

end Paper

/--
@paper: paper/a2-formalization.tex
@sha256: e70e8c9ccce1a365ace0f9dc6d87544fffe38a054ac4fbb14d9f402c1a7262a0
@section: Section 5, "One-way functions and P versus NP", paragraph "(A2) implies P ≠ NP (informal)" (source line 509)
@quote: "Hence $\mathsf{A2}_{\mathrm{faithful}}\Rightarrow\Pclass\neq\NPclass$."
@quote: "The relation $R=\{(x,k): x\text{ encodes }(1^n,p,P,Q)\text{ and }kP=Q\text{ with }k<2^{|x|}\}$ is decidable in polynomial time by double-and-add"
@quote: "If $\Pclass=\NPclass$, a witness can be found in polynomial time by the standard self-reducibility of $\NPclass$-search."
@note: The paper states this paragraph as an informal sketch. The Lean theorem
\`A2_implies_P_ne_NP\` formalizes it only as a conditional implication, so the transcription
keeps the sketch's two machine steps (the double-and-add verifier and the NP-search
self-reduction) as the two explicit hypotheses \`Paper.dlVerifierHyp\` and
\`Paper.witnessFinderHyp\`, and keeps Conjecture A2 (\`Paper.open_hypothesis\`) as the third.
Neither Conjecture A2 nor P ≠ NP is proved.
-/
def paper_claim_a2pnp : Prop :=
  Paper.dlVerifierHyp → Paper.witnessFinderHyp →
    EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper.open_hypothesis → Paper.pneNP

-- END PAPER TRANSCRIPTION

section Entries

open EllipticCurve_y2_x3_x2_12.LiuPass
open EllipticCurve_y2_x3_x2_12.A2Follow
open EllipticCurve_y2_x3_x2_12.A2FollowupSemantics

noncomputable section

theorem boolEnc_eq : Paper.boolEnc = finEncodingListBool := rfl

theorem pair_eq (x w : List Bool) : Paper.pair x w = pairBits x w := by
  unfold Paper.pair pairBits
  rw [EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.sd_eq]

theorem inp_eq' (F : ℕ → EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper.Inst) (n : ℕ)
    (Q : EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper.Pts F n) :
    EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper.inp F n Q =
      advInput (toRepo F) n Q :=
  inp_eq F n Q

theorem toRepo_ofRepo (I : ℕ → CurveInstance) : toRepo (ofRepo I) = I := by
  funext n; simp [toRepo, ofRepo]

theorem samp_ofRepo (I : ℕ → CurveInstance) :
    EllipticCurve_y2_x3_x2_12.A2FollowupSemantics.Paper.Samp (ofRepo I) ↔ Samplable I := by
  have h := samp_iff (ofRepo I)
  rw [toRepo_ofRepo] at h
  exact h

theorem ord_eq (I : ℕ → CurveInstance) (n : ℕ) :
    (ofRepo I n).ord = (curveFamily I).ord n := rfl

theorem dlVerifier_of_paper (h : Paper.dlVerifierHyp) : Hyp_DL_verifier_in_NP := by
  obtain ⟨V, hV, c, hcomp, hsound⟩ := h
  rw [boolEnc_eq] at hV
  simp only [pair_eq] at hcomp hsound
  refine ⟨V, hV, c, ?_, ?_⟩
  · intro I hS n Q hQ
    obtain ⟨w, hw, hacc⟩ := hcomp (ofRepo I) ((samp_ofRepo I).2 hS) n Q hQ
    have e : Paper.inp (ofRepo I) n Q = advInput I n Q := inp_eq' (ofRepo I) n Q
    rw [e] at hw hacc
    exact ⟨w, hw, hacc⟩
  · intro I hS n Q w hacc
    have h1 := hsound (ofRepo I) ((samp_ofRepo I).2 hS) n Q w
    have e : Paper.inp (ofRepo I) n Q = advInput I n Q := inp_eq' (ofRepo I) n Q
    rw [e] at h1
    exact h1 hacc

theorem dlVerifier_to_paper (h : Hyp_DL_verifier_in_NP) : Paper.dlVerifierHyp := by
  obtain ⟨V, hV, c, hcomp, hsound⟩ := h
  refine ⟨V, ?_, c, ?_, ?_⟩
  · rw [boolEnc_eq]; exact hV
  · intro F hS n Q hQ
    obtain ⟨w, hw, hacc⟩ := hcomp (toRepo F) ((samp_iff F).1 hS) n Q hQ
    have e : Paper.inp F n Q = advInput (toRepo F) n Q := inp_eq' F n Q
    refine ⟨w, ?_, ?_⟩
    · rw [e]; exact hw
    · rw [pair_eq, e]; exact hacc
  · intro F hS n Q w hacc
    have e : Paper.inp F n Q = advInput (toRepo F) n Q := inp_eq' F n Q
    rw [pair_eq, e] at hacc
    exact hsound (toRepo F) ((samp_iff F).1 hS) n Q w hacc

theorem dlVerifier_iff : Paper.dlVerifierHyp ↔ Hyp_DL_verifier_in_NP :=
  ⟨dlVerifier_of_paper, dlVerifier_to_paper⟩

theorem boolOutEnc_eq : Paper.boolOutEnc = finEncodingBoolBool := rfl

theorem inP_iff (L : Lang) : Paper.inP L ↔ InP L := by
  unfold Paper.inP InP DecidesInPolyTime
  rw [boolEnc_eq, boolOutEnc_eq]

theorem inNP_iff (L : Lang) : Paper.inNP L ↔ InNP L := by
  unfold Paper.inNP InNP
  rw [boolEnc_eq, boolOutEnc_eq]
  simp only [pair_eq]

theorem peqNP_iff : Paper.peqNP ↔ PeqNP := by
  unfold Paper.peqNP PeqNP
  constructor
  · intro h L hL; exact (inP_iff L).1 (h L ((inNP_iff L).2 hL))
  · intro h L hL; exact (inP_iff L).2 (h L ((inNP_iff L).1 hL))

theorem pneNP_iff : Paper.pneNP ↔ PneNP := by
  unfold Paper.pneNP PneNP
  exact not_congr peqNP_iff

theorem witnessFinder_iff : Paper.witnessFinderHyp ↔ Hyp_NP_witness_finder := by
  unfold Paper.witnessFinderHyp Hyp_NP_witness_finder
  simp only [boolEnc_eq, pair_eq]
  constructor
  · intro h hp V hV c
    exact h (peqNP_iff.2 hp) V hV c
  · intro h hp V hV c
    exact h (peqNP_iff.1 hp) V hV c

/-- What the repository proves: the conditional implication with all three hypotheses explicit. -/
def formal_claim_a2pnp : Prop :=
  Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder → HardCurveGenerator → PneNP

theorem intended_correspondence_a2pnp : formal_claim_a2pnp ↔ paper_claim_a2pnp := by
  unfold formal_claim_a2pnp paper_claim_a2pnp HardCurveGenerator
  constructor
  · intro h hDL hS hA2
    exact (pneNP_iff).2
      (h ((dlVerifier_iff).1 hDL) ((witnessFinder_iff).1 hS) ((open_iff).1 hA2))
  · intro h hDL hS hA2
    exact (pneNP_iff).1
      (h ((dlVerifier_iff).2 hDL) ((witnessFinder_iff).2 hS) ((open_iff).2 hA2))

/-- The public locked statement: the paper-side conditional implication, obtained from
\`A2_implies_P_ne_NP\` through the correspondence. -/
theorem A2_implies_P_ne_NP_locked : paper_claim_a2pnp :=
  (intended_correspondence_a2pnp).mp
    @EllipticCurve_y2_x3_x2_12.A2Follow.A2_implies_P_ne_NP

end

end Entries

end EllipticCurve_y2_x3_x2_12.A2ImplicationsSemantics
