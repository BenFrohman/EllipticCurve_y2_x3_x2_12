/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import EllipticCurve_y2_x3_x2_12.LiuPass.A2Audit
import EllipticCurve_y2_x3_x2_12.LiuPass.Assumptions
import EllipticCurve_y2_x3_x2_12.A2Follow.SanityChecks
import EllipticCurve_y2_x3_x2_12.A2Follow.BitAdequacy
import EllipticCurve_y2_x3_x2_12.A2Follow.TM2Hyp
import EllipticCurve_y2_x3_x2_12.A2Follow.Blinding
import EllipticCurve_y2_x3_x2_12.A2Follow.GGMCounting
import EllipticCurve_y2_x3_x2_12.A2Follow.ShoupGGM
import EllipticCurve_y2_x3_x2_12.A2Follow.ShoupPMF
import Mathlib.Probability.Distributions.Uniform

/-!
# Truth Gate lock for the (A2) paper (see `A2_TRUTH_GATE.md`)

For every theorem that `paper/a2-formalization.tex` states as Lean-checked (one entry each; see `A2_TRUTH_GATE.md`) there is

* `paper_claim_<id>`: an independent transcription of the paper's quoted statement, written only in
  Mathlib vocabulary and in the `PAPER TRANSCRIPTION` region below (`Paper.*`); it never mentions
  the repository's own declarations or `formal_claim_<id>`;
* `formal_claim_<id>`: the statement of the corresponding repository theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions by
  transport across an explicit bridge between the two vocabularies (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` of the repository theorem.

`A2_faithful` is **not** locked as a proved result: it appears only as the stated open hypothesis
`Paper.open_hypothesis`, and nothing here proves it.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Semantics

-- BEGIN PAPER TRANSCRIPTION
namespace Paper

open Computability Turing WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

/-- The Weierstrass curve with `[a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, -12]`, i.e. `y² = x³ + x² - 12`. -/
def Ecv (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, 1, 0, 0, -12⟩

/-- An instance: a prime `p ∤ 30` and a base point of `E(𝔽_p)`. -/
structure Inst where
  p : ℕ
  prime : p.Prime
  good : ¬ p ∣ 30
  pt : (Ecv (ZMod p)).toAffine.Point

/-- The points of `E(𝔽_{pₙ})` at security parameter `n`. -/
abbrev Pts (F : ℕ → Inst) (n : ℕ) : Type := (Ecv (ZMod (F n).p)).toAffine.Point

/-- The order `ordₙ = addOrderOf Pₙ`. -/
def Inst.ord (I : Inst) : ℕ :=
  haveI : Fact I.p.Prime := ⟨I.prime⟩
  addOrderOf I.pt

/-- Inversion success: the fraction of `k < ordₙ` with `Aₙ(kPₙ)·Pₙ = kPₙ`. -/
def invP (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) (n : ℕ) : ℚ :=
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  (({k : ℕ | k < (F n).ord ∧ (A n (k • (F n).pt)) • (F n).pt = k • (F n).pt}.ncard : ℕ) : ℚ) /
    ((F n).ord : ℚ)

/-- Description success: the fraction of `k < ordₙ` with `Bₙ(kPₙ) = min {m : mPₙ = kPₙ}`. -/
def descP (F : ℕ → Inst) (B : ∀ n, Pts F n → ℕ) (n : ℕ) : ℚ :=
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  (({k : ℕ | k < (F n).ord ∧ B n (k • (F n).pt) = sInf {m : ℕ | m • (F n).pt = k • (F n).pt}}.ncard
      : ℕ) : ℚ) / ((F n).ord : ℚ)

/-- Output reduction modulo `ordₙ`. -/
def redP (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) : ∀ n, Pts F n → ℕ :=
  fun n Q => A n Q % (F n).ord

/-- Negligible: for every `c` there is `N` with `ε(n) ≤ (n+1)^(-c)` for all `n ≥ N`. -/
def Negl (ε : ℕ → ℚ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ (((n : ℚ) + 1) ^ c)⁻¹

/-- Bit strings are encoded as themselves. -/
def boolEnc : FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstanceAs (Fintype Bool)

/-- Self-delimiting code of a natural number: every bit of its binary expansion doubled, then `10`. -/
def sd (m : ℕ) : List Bool := (encodeNat m).foldr (fun b acc => b :: b :: acc) [true, false]

/-- Code of a point: `0` for the point at infinity, `1 ⟨x⟩ ⟨y⟩` otherwise. -/
def ptCode {p : ℕ} : (Ecv (ZMod p)).toAffine.Point → List Bool
  | .zero => [false]
  | @Point.some _ _ _ x y _ => true :: (sd x.val ++ sd y.val)

/-- The adversary's input `1ⁿ 0 ⟨pₙ⟩ ⟨Pₙ⟩ ⟨Q⟩`. -/
def inp (F : ℕ → Inst) (n : ℕ) (Q : Pts F n) : List Bool :=
  List.replicate n true ++ false :: (sd (F n).p ++ ptCode (F n).pt ++ ptCode Q)

/-- A polynomial-time adversary: one polynomial-time Turing machine `f`, uniform in `n`, with
output read as a natural number. -/
def PolyAdv (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc f) ∧
    ∀ n Q, A n Q = decodeNat (f (inp F n Q))

/-- `B` is a polynomial-time adversary or the reduction modulo `ord` of one. -/
def InCls (F : ℕ → Inst) (B : ∀ n, Pts F n → ℕ) : Prop :=
  ∃ A, PolyAdv F A ∧ (B = A ∨ B = redP F A)

/-- (A2) for the family `F`: every member of the class has negligible description success. -/
def A2I (F : ℕ → Inst) : Prop := ∀ B, InCls F B → Negl (descP F B)

/-- One-wayness against the class: every member inverts with negligible success. -/
def OWI (F : ℕ → Inst) : Prop := ∀ B, InCls F B → Negl (invP F B)

/-- The public parameters `⟨pₙ⟩ ⟨Pₙ⟩` are generated from `1ⁿ` by a polynomial-time machine. -/
def Samp (F : ℕ → Inst) : Prop :=
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc g) ∧
    ∀ n, g (List.replicate n true) = sd (F n).p ++ ptCode (F n).pt

/-- The explicit lower bound against every polynomial-time Turing machine. -/
def CoreP (F : ℕ → Inst) : Prop :=
  ∀ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc f) →
    ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      invP F (fun m Q => decodeNat (f (inp F m Q))) n ≤ (((n : ℚ) + 1) ^ c)⁻¹

/-- **Stated open hypothesis, not proved and not claimed:** some polynomial-time samplable family
satisfies (A2). No theorem of this development proves it. -/
def open_hypothesis : Prop := ∃ F, Samp F ∧ A2I F

/-! ### Definitions for the follow-up statements (Mathlib vocabulary only) -/

/-- A fixed-length codec between `Fin (2 ^ n)` and `n`-bit lists. -/
structure Codec (n : ℕ) where
  enc : Fin (2 ^ n) → List Bool
  dec : List Bool → Option (Fin (2 ^ n))
  len : ∀ x, (enc x).length = n
  dec_enc : ∀ x, dec (enc x) = some x
  inj : Function.Injective enc

/-- The tape function `g` computes the bit map `h` on codewords. -/
def Impl {n m : ℕ} (cn : Codec n) (cm : Codec m) (g : List Bool → List Bool)
    (h : Fin (2 ^ n) → Fin (2 ^ m)) : Prop :=
  ∀ x, g (cn.enc x) = cm.enc (h x)

/-- Hypothesis (not proved): sequential composition of polynomial-time machines. -/
def PolyComp : Prop :=
  ∀ {α β γ : Type} (ea : FinEncoding α) (eb : FinEncoding β) (ec : FinEncoding γ)
    (f : α → β) (g : β → γ),
    Nonempty (TM2ComputableInPolyTime ea eb f) →
    Nonempty (TM2ComputableInPolyTime eb ec g) →
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f))

/-- Hypothesis (not proved): the duplicate-and-compare gadget. -/
def PolySelfEq : Prop :=
  ∀ h : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc h) →
    Nonempty (TM2ComputableInPolyTime boolEnc finEncodingBoolBool (fun w => decide (h w = w)))

/-- Inversion success for a generation family `(G, P)`. -/
def invG (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n) (A : ∀ n, G n → ℕ) (n : ℕ) : ℚ :=
  (({k : ℕ | k < addOrderOf (P n) ∧ (A n (k • P n)) • P n = k • P n}.ncard : ℕ) : ℚ) /
    (addOrderOf (P n) : ℚ)

/-- Description success for a generation family `(G, P)`. -/
def descG (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n) (B : ∀ n, G n → ℕ) (n : ℕ) : ℚ :=
  (({k : ℕ | k < addOrderOf (P n) ∧ B n (k • P n) = sInf {m : ℕ | m • P n = k • P n}}.ncard
      : ℕ) : ℚ) / (addOrderOf (P n) : ℚ)

/-- The base-point orders grow faster than every polynomial. -/
def SuperP (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((n : ℚ) + 1) ^ c ≤ (addOrderOf (P n) : ℚ)

end

end Paper

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Equivalence and reduction
@quote: "For every $I$: $\mathsf{A2}_I$ if and only if every polynomial-time adversary $A$ (not closed under \lean{reduce}) has negligible inversion success $\invS(A)$."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "A sequence $\varepsilon\colon\mathbb{N}\to\mathbb{Q}$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N$ with $\varepsilon(n)\le (n+1)^{-c}$ for all $n\ge N$."
@quote: "\invS(A)(n)=\frac{\bigl|\{k<\ord_n:\ A_n(kP_n)\cdot P_n=kP_n\}\bigr|}{\ord_n},\\[2pt]"
-/
def paper_claim_iffpoly : Prop :=
  ∀ F : ℕ → Paper.Inst,
    Paper.A2I F ↔ ∀ A, Paper.PolyAdv F A → Paper.Negl (Paper.invP F A)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Equivalence and reduction
@quote: "For every $I$: $\mathsf{A2}_I\iff\mathsf{OW}_I$, i.e.\ (A2) is exactly one-wayness of $k\mapsto kP_n$ against the class $\mathrm{polyClass}(I)$."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "Every member of $\mathrm{polyClass}(I)$ inverts $k\mapsto kP_n$ with negligible probability."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "A sequence $\varepsilon\colon\mathbb{N}\to\mathbb{Q}$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N$ with $\varepsilon(n)\le (n+1)^{-c}$ for all $n\ge N$."
@quote: "\invS(A)(n)=\frac{\bigl|\{k<\ord_n:\ A_n(kP_n)\cdot P_n=kP_n\}\bigr|}{\ord_n},\\[2pt]"
-/
def paper_claim_iffow : Prop :=
  ∀ F : ℕ → Paper.Inst, Paper.A2I F ↔ Paper.OWI F

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Equivalence and reduction
@quote: "$\mathsf{A2}_{\mathrm{faithful}}\iff\mathsf{Core}$: some polynomial-time samplable family satisfies (A2) if and only if some polynomial-time samplable family has the property that \emph{every} polynomial-time Turing machine inverts it with negligible probability."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "The public parameters are generated by a polynomial-time Turing machine from $1^n$: there is a single $g$ computed by a polynomial-time \mlean{FinTM2} with $g(1^n)=\langle p_n\rangle\langle P_n\rangle$ for every $n$."
@quote: "The explicit right-hand side of Theorem~\ref{thm:iffcore}: there is a polynomial-time samplable family $I$ such that every polynomial-time Turing machine $f$ inverts the generator with negligible probability, i.e.\ $\forall c\,\exists N\,\forall n\ge N$, $\invS\bigl(m,Q\mapsto\mathrm{decodeNat}(f(\mathrm{advInput}\,I\,m\,Q))\bigr)(n)\le(n+1)^{-c}$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
@quote: "A sequence $\varepsilon\colon\mathbb{N}\to\mathbb{Q}$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N$ with $\varepsilon(n)\le (n+1)^{-c}$ for all $n\ge N$."
-/
def paper_claim_iffcore : Prop :=
  (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.A2I F) ↔
    (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.CoreP F)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Equivalence and reduction
@quote: "If $\mathsf{A2}_{\mathrm{faithful}}$, then there is a polynomial-time samplable family $I$ such that $k\mapsto kP_n$ is one-way against $\mathrm{polyClass}(I)$."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "The public parameters are generated by a polynomial-time Turing machine from $1^n$: there is a single $g$ computed by a polynomial-time \mlean{FinTM2} with $g(1^n)=\langle p_n\rangle\langle P_n\rangle$ for every $n$."
@quote: "Every member of $\mathrm{polyClass}(I)$ inverts $k\mapsto kP_n$ with negligible probability."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
-/
def paper_claim_owfaith : Prop :=
  (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.A2I F) →
    ∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.OWI F

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "For every $I$, the constant adversary $(n,Q)\mapsto0$ belongs to $\mathrm{polyClass}(I)$."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
-/
def paper_claim_zeromem : Prop :=
  ∀ F : ℕ → Paper.Inst, Paper.InCls F (fun _ _ => 0)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "For every $I$, $\mathrm{polyClass}(I)$ is non-empty."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
-/
def paper_claim_nonempty : Prop :=
  ∀ F : ℕ → Paper.Inst, ∃ B, Paper.InCls F B

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "For every generation family $F$ and every $n$, the constant adversary succeeds at computing the minimal description with probability exactly $1/\ord_n$: $\descS(0)(n)=1/\ord_n$."
@quote: "$\ord_n:=\operatorname{addOrderOf}(P_n)$, $\gen_n(k):=k\cdot P_n$ and $\minDesc_n(Q):=\min\{k\in\mathbb{N}:kP_n=Q\}$ (and $0$ if there is no such $k$)."
@quote: "\descS(B)(n)=\frac{\bigl|\{k<\ord_n:\ B_n(kP_n)=\minDesc_n(kP_n)\}\bigr|}{\ord_n}."
-/
def paper_claim_descz : Prop :=
  ∀ (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n),
    (∀ n, IsOfFinAddOrder (P n)) → ∀ n : ℕ,
      (({k : ℕ | k < addOrderOf (P n) ∧ 0 = sInf {m : ℕ | m • P n = k • P n}}.ncard : ℕ) : ℚ) /
        (addOrderOf (P n) : ℚ) = 1 / (addOrderOf (P n) : ℚ)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "If $\mathsf{A2}_I$, then $n\mapsto1/\ord_n$ is negligible."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "A sequence $\varepsilon\colon\mathbb{N}\to\mathbb{Q}$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N$ with $\varepsilon(n)\le (n+1)^{-c}$ for all $n\ge N$."
@quote: "$\ord_n:=\operatorname{addOrderOf}(P_n)$, $\gen_n(k):=k\cdot P_n$ and $\minDesc_n(Q):=\min\{k\in\mathbb{N}:kP_n=Q\}$ (and $0$ if there is no such $k$)."
-/
def paper_claim_negl : Prop :=
  ∀ F : ℕ → Paper.Inst, Paper.A2I F → Paper.Negl (fun n => 1 / ((F n).ord : ℚ))

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "If $\mathsf{Bdd}(I,M)$ for some $M$, then $\neg\,\mathsf{A2}_I$: (A2) fails for every family of bounded order."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "For a family $I$ and $M\in\mathbb{N}$: $\ord_n\le M$ for all $n$."
@quote: "$\ord_n:=\operatorname{addOrderOf}(P_n)$, $\gen_n(k):=k\cdot P_n$ and $\minDesc_n(Q):=\min\{k\in\mathbb{N}:kP_n=Q\}$ (and $0$ if there is no such $k$)."
-/
def paper_claim_bounded : Prop :=
  ∀ (F : ℕ → Paper.Inst) (M : ℕ), (∀ n, (F n).ord ≤ M) → ¬ Paper.A2I F

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: The audit theorems
@quote: "For the constant family $I_n=(p,P)=(7,(2,0))$, $\neg\,\mathsf{A2}_I$."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "$\ord_n:=\operatorname{addOrderOf}(P_n)$, $\gen_n(k):=k\cdot P_n$ and $\minDesc_n(Q):=\min\{k\in\mathbb{N}:kP_n=Q\}$ (and $0$ if there is no such $k$)."
-/
def paper_claim_seven : Prop :=
  ∃ h : (Paper.Ecv (ZMod 7)).toAffine.Nonsingular 2 0,
    ¬ Paper.A2I (fun _ => (⟨7, by norm_num, by decide, WeierstrassCurve.Affine.Point.some h⟩ : Paper.Inst))

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Counting facts
@quote: "Write $\mathsf{Bits}\,n=\mathrm{Fin}(2^n)$."
@quote: "For every $M\colon\mathsf{Bits}\,s\to\mathsf{Bits}\,m$ the image of $M$ has at most $2^s$ elements."
-/
def paper_claim_pigeon : Prop :=
  ∀ (m s : ℕ) (M : Fin (2 ^ s) → Fin (2 ^ m)), (Set.range M).ncard ≤ 2 ^ s

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Counting facts
@quote: "Write $\mathsf{Bits}\,n=\mathrm{Fin}(2^n)$."
@quote: "For all $G\colon\mathsf{Bits}\,n\to\mathsf{Bits}\,m$ and all $f\colon\mathsf{Bits}\,m\to\mathsf{Bits}\,n$,"
@quote: "\frac{|\{y: G(f(y))=y\}|}{2^m}\;\le\;\frac{2^n}{2^m}."
@quote: "That is: against a \emph{uniform} $y$, every function (computable or not) inverts $G$ with probability at most $2^n/2^m$."
-/
def paper_claim_unifbound : Prop :=
  ∀ (n m : ℕ) (G : Fin (2 ^ n) → Fin (2 ^ m)) (f : Fin (2 ^ m) → Fin (2 ^ n)),
    (Fintype.card {y : Fin (2 ^ m) // G (f y) = y} : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n / (2 : ℚ) ^ m

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Counting facts
@quote: "Write $\mathsf{Bits}\,n=\mathrm{Fin}(2^n)$."
@quote: "Let $G\colon\mathsf{Bits}\,n\to\mathsf{Bits}\,m$, $f\colon\mathsf{Bits}\,m\to\mathsf{Bits}\,n$, and let $D(y):=[\,G(f(y))=y\,]$. If $\varepsilon\le\Pr_x[G(f(G(x)))=G(x)]$ with $x$ uniform on $\mathsf{Bits}\,n$, then"
@quote: "\varepsilon-\frac{2^n}{2^m}\;\le\;\Pr_{x}[D(G(x))]-\Pr_{y}[D(y)],"
@quote: "with $y$ uniform on $\mathsf{Bits}\,m$ (the \emph{counting} form of ``inverter $\Rightarrow$ distinguisher'')."
-/
def paper_claim_advantage : Prop :=
  ∀ (n m : ℕ) (G : Fin (2 ^ n) → Fin (2 ^ m)) (f : Fin (2 ^ m) → Fin (2 ^ n)) (ε : ℚ),
    ε ≤ (Fintype.card {x : Fin (2 ^ n) // G (f (G x)) = G x} : ℚ) / (2 : ℚ) ^ n →
    ε - (2 : ℚ) ^ n / (2 : ℚ) ^ m ≤
      (Fintype.card {x : Fin (2 ^ n) // G (f (G x)) = G x} : ℚ) / (2 : ℚ) ^ n -
        (Fintype.card {y : Fin (2 ^ m) // G (f y) = y} : ℚ) / (2 : ℚ) ^ m

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Tape-level adequacy and the conditional reduction
@quote: "Write $\mathsf{Bits}\,n=\mathrm{Fin}(2^n)$."
@quote: "To speak about Turing machines one needs a link between maps on $\mathsf{Bits}\,n$ and functions on bit lists. A fixed-length codec and the notion ``\emph{the machine implements the bit map on codewords}'' are"
@quote: "If $G_{\mathrm{tm}}$ and $f_{\mathrm{tm}}$ implement $G$ and $f$ on codewords (\lean{ImplementsOnBits}), then for every $y\in\mathsf{Bits}\,m$ the tape-level test $w\mapsto[\,G_{\mathrm{tm}}(f_{\mathrm{tm}}(w))=w\,]$ accepts the codeword of $y$ if and only if $G(f(y))=y$."
-/
def paper_claim_adequacy : Prop :=
  ∀ (n m : ℕ) (cn : Paper.Codec n) (cm : Paper.Codec m) (Gt ft : List Bool → List Bool)
    (G : Fin (2 ^ n) → Fin (2 ^ m)) (f : Fin (2 ^ m) → Fin (2 ^ n)),
    Paper.Impl cn cm Gt G → Paper.Impl cm cn ft f →
    ∀ y : Fin (2 ^ m),
      (fun w : List Bool => decide (Gt (ft w) = w)) (cm.enc y) = true ↔ G (f y) = y

open Computability Turing in
/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Tape-level adequacy and the conditional reduction
@quote: "Sequential composition of polynomial-time machines: if $f\colon\alpha\to\beta$ and $g\colon\beta\to\gamma$ are computed by polynomial-time \mlean{FinTM2} machines (for the given finite encodings), so is $g\circ f$."
@quote: "The duplicate-and-compare gadget: if $h$ is computed by a polynomial-time machine, so is $w\mapsto[\,h(w)=w\,]$."
@quote: "Assume Hypotheses~\ref{hyp:comp} and~\ref{hyp:selfeq}. If $G,f\colon\mathrm{List}\,\mathrm{Bool}\to\mathrm{List}\,\mathrm{Bool}$ are computed by polynomial-time machines, then $y\mapsto[\,G(f(y))=y\,]$ is computed by a polynomial-time \mlean{FinTM2}."
-/
def paper_claim_distpoly : Prop :=
  Paper.PolyComp → Paper.PolySelfEq →
  ∀ G f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime Paper.boolEnc Paper.boolEnc G) →
    Nonempty (TM2ComputableInPolyTime Paper.boolEnc Paper.boolEnc f) →
    Nonempty (TM2ComputableInPolyTime Paper.boolEnc finEncodingBoolBool
      (fun y => decide (G (f y) = y)))

open Computability Turing in
/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Tape-level adequacy and the conditional reduction
@quote: "Write $\mathsf{Bits}\,n=\mathrm{Fin}(2^n)$."
@quote: "To speak about Turing machines one needs a link between maps on $\mathsf{Bits}\,n$ and functions on bit lists. A fixed-length codec and the notion ``\emph{the machine implements the bit map on codewords}'' are"
@quote: "Sequential composition of polynomial-time machines: if $f\colon\alpha\to\beta$ and $g\colon\beta\to\gamma$ are computed by polynomial-time \mlean{FinTM2} machines (for the given finite encodings), so is $g\circ f$."
@quote: "The duplicate-and-compare gadget: if $h$ is computed by a polynomial-time machine, so is $w\mapsto[\,h(w)=w\,]$."
@quote: "Assume Hypotheses~\ref{hyp:comp} and~\ref{hyp:selfeq}. Let $G\colon\mathsf{Bits}\,n\to\mathsf{Bits}\,m$ and $f\colon\mathsf{Bits}\,m\to\mathsf{Bits}\,n$ be implemented on codewords by polynomial-time machines $G_{\mathrm{tm}}$, $f_{\mathrm{tm}}$, and suppose $f$ inverts $G$ on the image of a uniform input with probability at least $\varepsilon$. Then there is a polynomial-time \mlean{FinTM2} test $D$ with"
@quote: "(i) $D(\mathrm{enc}(y))=\mathsf{true}\iff G(f(y))=y$, and"
@quote: "(ii) $\varepsilon-2^n/2^m\le\Pr_x[G(f(G(x)))=G(x)]-\Pr_y[G(f(y))=y]$, i.e.\ $D$ distinguishes $G(x)$ from a uniform string with advantage at least $\varepsilon-2^{n-m}$."
-/
def paper_claim_fullred : Prop :=
  Paper.PolyComp → Paper.PolySelfEq →
  ∀ (n m : ℕ) (cn : Paper.Codec n) (cm : Paper.Codec m) (Gt ft : List Bool → List Bool)
    (G : Fin (2 ^ n) → Fin (2 ^ m)) (f : Fin (2 ^ m) → Fin (2 ^ n)),
    Paper.Impl cn cm Gt G → Paper.Impl cm cn ft f →
    Nonempty (TM2ComputableInPolyTime Paper.boolEnc Paper.boolEnc Gt) →
    Nonempty (TM2ComputableInPolyTime Paper.boolEnc Paper.boolEnc ft) →
    ∀ ε : ℚ,
      ε ≤ (Fintype.card {x : Fin (2 ^ n) // G (f (G x)) = G x} : ℚ) / (2 : ℚ) ^ n →
      ∃ D : List Bool → Bool,
        Nonempty (TM2ComputableInPolyTime Paper.boolEnc finEncodingBoolBool D) ∧
        (∀ y : Fin (2 ^ m), D (cm.enc y) = true ↔ G (f y) = y) ∧
        ε - (2 : ℚ) ^ n / (2 : ℚ) ^ m ≤
          (Fintype.card {x : Fin (2 ^ n) // G (f (G x)) = G x} : ℚ) / (2 : ℚ) ^ n -
            (Fintype.card {y : Fin (2 ^ m) // G (f y) = y} : ℚ) / (2 : ℚ) ^ m

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Blinding
@quote: "For $y\in\langle P\rangle$ the map $r\mapsto y+rP$ from $\mathbb{Z}/N$ ($N=\operatorname{ord}P$) to $\langle P\rangle$ is a bijection, so a uniform blinding scalar $r$ yields a uniform element of $\langle P\rangle$ whose discrete logarithm is shifted by $r$."
@quote: "For every instance $I$ and every $y\in\langle I.P\rangle\le\EC(\mathbb{F}_{p})$, the blinding map $r\mapsto y+rP$ is a bijection from $\mathbb{Z}/\operatorname{ord}P$ onto $\langle P\rangle$."
-/
def paper_claim_blindbij : Prop :=
  ∀ I : Paper.Inst,
    haveI : Fact I.p.Prime := ⟨I.prime⟩
    ∀ y ∈ AddSubgroup.zmultiples I.pt,
      (∀ r : ZMod I.ord, y + r.val • I.pt ∈ AddSubgroup.zmultiples I.pt) ∧
      Function.Injective (fun r : ZMod I.ord => y + r.val • I.pt) ∧
      ∀ z ∈ AddSubgroup.zmultiples I.pt, ∃ r : ZMod I.ord, y + r.val • I.pt = z

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Blinding
@quote: "For $y\in\langle P\rangle$ the map $r\mapsto y+rP$ from $\mathbb{Z}/N$ ($N=\operatorname{ord}P$) to $\langle P\rangle$ is a bijection, so a uniform blinding scalar $r$ yields a uniform element of $\langle P\rangle$ whose discrete logarithm is shifted by $r$."
@quote: "For every instance $I$ and all $y,z\in\langle I.P\rangle$ there is exactly one $r\in\mathbb{Z}/\operatorname{ord}P$ with $y+rP=z$."
-/
def paper_claim_blinduni : Prop :=
  ∀ I : Paper.Inst,
    haveI : Fact I.p.Prime := ⟨I.prime⟩
    ∀ y ∈ AddSubgroup.zmultiples I.pt, ∀ z ∈ AddSubgroup.zmultiples I.pt,
      ∃! r : ZMod I.ord, y + r.val • I.pt = z

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Generic-group collision counting only
@quote: "Let $p$ be prime and $u\neq v$ in $\mathbb{F}_p\times\mathbb{F}_p$. Then $|\{s\in\mathbb{F}_p: u_1s+u_2=v_1s+v_2\}|\le1$."
-/
def paper_claim_collpair : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p), u ≠ v →
    {s : ZMod p | u.1 * s + u.2 = v.1 * s + v.2}.ncard ≤ 1

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Generic-group collision counting only
@quote: "For every list $L$ of $q$ linear forms, the set of secrets on which two distinct forms of $L$ collide has at most $q(q-1)$ elements."
-/
def paper_claim_badsec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin q → ZMod p × ZMod p),
    {s : ZMod p | ∃ i j, i ≠ j ∧ L i ≠ L j ∧
      (L i).1 * s + (L i).2 = (L j).1 * s + (L j).2}.ncard ≤ q * (q - 1)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Generic-group collision counting only
@quote: "If $0<p$ and $\tfrac12\le q(q-1)/p$ (as a real number), then $\sqrt{p/2}\le q$."
-/
def paper_claim_sqrtq : Prop :=
  ∀ p q : ℕ, 0 < p → (1 : ℝ) / 2 ≤ (q : ℝ) * ((q : ℝ) - 1) / (p : ℝ) →
    Real.sqrt ((p : ℝ) / 2) ≤ (q : ℝ)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Generic-group collision counting only
@quote: "If $0<p$, $2^n\le p$ and $\tfrac12\le q(q-1)/p$, then $2^{\lfloor n/2\rfloor-1}\le q$ (natural-number subtraction and division)."
-/
def paper_claim_expq : Prop :=
  ∀ n p q : ℕ, 0 < p → 2 ^ n ≤ p → (1 : ℝ) / 2 ≤ (q : ℝ) * ((q : ℝ) - 1) / (p : ℝ) →
    2 ^ (n / 2 - 1) ≤ q

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: (A2) for blind adversaries
@quote: "A sequence $\varepsilon\colon\mathbb{N}\to\mathbb{Q}$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N$ with $\varepsilon(n)\le (n+1)^{-c}$ for all $n\ge N$."
@quote: "Here \lean{OneWay C} says that every member of the class $C$ inverts the generator with negligible probability, and \lean{MinDescHard C} says that every member computes the minimal description with negligible probability. The abstract bridge (no machine model yet) is"
@quote: "Besides the audit of Section~\ref{sec:audit} (which shows (A2) is not trivially true), the file \file{Assumptions.lean} shows that (A2)-style hardness is satisfiable for a trivial class. The \emph{blind} adversaries are those whose output does not depend on the input point; \lean{SuperPoly} says the base-point orders grow faster than every polynomial."
@quote: "If $F$ is a generation family with $\mathrm{SuperPoly}(F)$, then $\mathsf{MinDescHard}(\mathrm{blindAdv}\,F)$ and $\mathsf{OneWay}(\mathrm{blindAdv}\,F)$."
-/
def paper_claim_blindhard : Prop :=
  ∀ (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n),
    (∀ n, IsOfFinAddOrder (P n)) → Paper.SuperP G P →
    (∀ B : ∀ n, G n → ℕ, (∃ g : ℕ → ℕ, ∀ n Q, B n Q = g n) → Paper.Negl (Paper.descG G P B)) ∧
    (∀ A : ∀ n, G n → ℕ, (∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n) → Paper.Negl (Paper.invG G P A))

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: (A2) for blind adversaries
@quote: "Besides the audit of Section~\ref{sec:audit} (which shows (A2) is not trivially true), the file \file{Assumptions.lean} shows that (A2)-style hardness is satisfiable for a trivial class. The \emph{blind} adversaries are those whose output does not depend on the input point; \lean{SuperPoly} says the base-point orders grow faster than every polynomial."
@quote: "The family \lean{cyclicFamily}, with $G_n=\mathbb{Z}/(n+1)^n$ and $P_n=1$, satisfies $\mathrm{SuperPoly}$."
-/
def paper_claim_cyclic : Prop :=
  Paper.SuperP (fun n => ZMod ((n + 1) ^ n)) (fun n => (1 : ZMod ((n + 1) ^ n)))

namespace Paper

/-- The generic-group experiment of the paper on secret `x`, after `k` queries: the table of
group elements of `ZMod p` and the list of oracle replies. Initially the table is `[1, x]`; the
reply to the second entry says whether it equals the first. A query `(i, j, a, b)`, chosen by
`Q` from the replies so far, appends `a · Tᵢ + b · Tⱼ` (an out-of-range handle reads `0`), and
the reply lists, for each earlier entry, whether it equals the new one. -/
def ggmRun {p : ℕ} (Q : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p) (x : ZMod p) :
    ℕ → List (ZMod p) × List (List Bool)
  | 0 => ([1, x], [[], [decide (1 = x)]])
  | k + 1 =>
    let s := ggmRun Q x k
    let c := Q s.2
    let v := c.2.2.1 * s.1.getD c.1 0 + c.2.2.2 * s.1.getD c.2.1 0
    (s.1 ++ [v], s.2 ++ [s.1.map (fun u => decide (u = v))])

end Paper

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Shoup's generic-group bound in Maurer's handle model
@quote: "Let $p$ be prime and let $aX+b$ and $cX+d$ be distinct linear polynomials over $\mathbb{F}_p$, i.e.\ $(a,b)\neq(c,d)$. Then they agree at most at one point: if $ax+b=cx+d$ and $ay+b=cy+d$, then $x=y$."
-/
def paper_claim_shoupa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c d : ZMod p), (a, b) ≠ (c, d) →
    ∀ x y : ZMod p, a * x + b = c * x + d → a * y + b = c * y + d → x = y

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Shoup's generic-group bound in Maurer's handle model
@quote: "Let $p$ be prime and let $L_1,\dots,L_m$ be linear polynomials over $\mathbb{F}_p$, not necessarily distinct. The set of $x\in\mathbb{F}_p$ with $L_i(x)=L_j(x)$ for some $i<j$ such that $L_i\neq L_j$ has at most $\binom m2$ elements."
-/
def paper_claim_shoupb : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (L : Fin m → ZMod p × ZMod p),
    {x : ZMod p | ∃ i j : Fin m, i < j ∧ L i ≠ L j ∧
      (L i).1 * x + (L i).2 = (L j).1 * x + (L j).2}.ncard ≤ m.choose 2

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Shoup's generic-group bound in Maurer's handle model
@quote: "Let $p$ be prime, $q\in\mathbb{N}$, and $L_1,\dots,L_{q+2}$ linear polynomials over $\mathbb{F}_p$. For $x$ uniform on $\mathbb{F}_p$, the probability that $L_i(x)=L_j(x)$ for some $i<j$ such that $L_i\neq L_j$ is at most $(q+2)^2/(2p)$."
-/
def paper_claim_shoupc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin (q + 2) → ZMod p × ZMod p),
    ({x : ZMod p | ∃ i j : Fin (q + 2), i < j ∧ L i ≠ L j ∧
      (L i).1 * x + (L i).2 = (L j).1 * x + (L j).2}.ncard : ℝ) / p ≤ ((q : ℝ) + 2) ^ 2 / (2 * p)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Shoup's generic-group bound in Maurer's handle model
@quote: "Let $p$ be prime. For every deterministic generic algorithm that makes $q$ queries, and $x$ uniform on $\mathbb{F}_p$, the probability that the algorithm outputs $x$ is at most $\bigl(\binom{q+2}{2}+1\bigr)/p$."
@quote: "The oracle keeps a table of elements of the additive group $\mathbb{F}_p$, initially $(1,x)$ for a secret $x$, and the algorithm is told whether $x=1$. A deterministic generic algorithm never sees table entries. At each of its $q$ steps it chooses, from the replies it has seen so far, handles $i,j$ and scalars $a,b$; the oracle appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and replies, for every earlier entry, whether it equals the new one. At the end the algorithm outputs a guess computed from all the replies."
-/
def paper_claim_shoupd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p)
    (G : List (List Bool) → ZMod p) (q : ℕ),
    ({x : ZMod p | G (Paper.ggmRun Q x q).2 = x}.ncard : ℝ) / p ≤
      (((q + 2).choose 2 : ℝ) + 1) / p

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Shoup's generic-group bound in Maurer's handle model
@quote: "Let $p$ be prime. For every deterministic generic algorithm that makes $q$ queries, and $x$ uniform on $\mathbb{F}_p$, the probability that the algorithm outputs $x$ is at most $(q+2)^2/(2p)$."
@quote: "The oracle keeps a table of elements of the additive group $\mathbb{F}_p$, initially $(1,x)$ for a secret $x$, and the algorithm is told whether $x=1$. A deterministic generic algorithm never sees table entries. At each of its $q$ steps it chooses, from the replies it has seen so far, handles $i,j$ and scalars $a,b$; the oracle appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and replies, for every earlier entry, whether it equals the new one. At the end the algorithm outputs a guess computed from all the replies."
-/
def paper_claim_shoupdsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p)
    (G : List (List Bool) → ZMod p) (q : ℕ),
    ({x : ZMod p | G (Paper.ggmRun Q x q).2 = x}.ncard : ℝ) / p ≤ ((q : ℝ) + 2) ^ 2 / (2 * p)

namespace Paper

/-- The real table of the randomized game on secret `x` after the moves `ms` (newest first). -/
def rgReal {p : ℕ} {M : Type} (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (x : ZMod p) :
    List M → List (ZMod p) × List (List Bool)
  | [] => ([1, x], [[], [decide (1 = x)]])
  | m :: ms =>
    let s := rgReal Qm x ms
    let c := Qm m
    let v := c.2.2.1 * s.1.getD c.1 0 + c.2.2.2 * s.1.getD c.2.1 0
    (s.1 ++ [v], s.2 ++ [s.1.map (fun u => decide (u = v))])

/-- The simulated table of linear polynomials `(a, b) = aX + b`, starting from `1 = (0, 1)` and
`X = (1, 0)`, after the moves `ms` (newest first). -/
def rgSim {p : ℕ} {M : Type} (Qm : M → ℕ × ℕ × ZMod p × ZMod p) :
    List M → List (ZMod p × ZMod p) × List (List Bool)
  | [] => ([(0, 1), (1, 0)], [[], [decide (((0 : ZMod p), (1 : ZMod p)) = (1, 0))]])
  | m :: ms =>
    let s := rgSim Qm ms
    let c := Qm m
    let u := s.1.getD c.1 (0, 0)
    let w := s.1.getD c.2.1 (0, 0)
    let v := (c.2.2.1 * u.1 + c.2.2.2 * w.1, c.2.2.1 * u.2 + c.2.2.2 * w.2)
    (s.1 ++ [v], s.2 ++ [s.1.map (fun t => decide (t = v))])

/-- `k` moves, each drawn from `St` given the past moves and the replies `view` shows. -/
noncomputable def rgPlay {p : ℕ} {M : Type} (St : List M → List (List Bool) → PMF M)
    (view : List M → List (List Bool)) : ℕ → PMF (List M)
  | 0 => PMF.pure []
  | k + 1 => (rgPlay (p := p) St view k).bind fun ms =>
      (St ms (view ms)).bind fun m => PMF.pure (m :: ms)

/-- The real game: uniform secret, `q` moves against the real table, final guess. -/
noncomputable def realG {p : ℕ} [Fact p.Prime] {M : Type} (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ) :
    PMF ((List M × ZMod p) × ZMod p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (rgPlay (p := p) St (fun ms => (rgReal Qm x ms).2) q).bind fun ms =>
      (Gs ms (rgReal Qm x ms).2).bind fun g => PMF.pure ((ms, g), x)

/-- The ideal game: `q` moves against the simulated table, final guess, then an independent
uniform secret. -/
noncomputable def idealG {p : ℕ} [Fact p.Prime] {M : Type} (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ) :
    PMF ((List M × ZMod p) × ZMod p) :=
  (rgPlay (p := p) St (fun ms => (rgSim Qm ms).2) q).bind fun ms =>
    (Gs ms (rgSim Qm ms).2).bind fun g =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure ((ms, g), x)

end Paper

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime and $q\in\mathbb{N}$. Let $\mu$ be any probability distribution on finite sets of linear polynomials over $\mathbb{F}_p$ whose support consists of sets of at most $q+2$ polynomials. If $T$ is drawn from $\mu$ and $x$ is uniform on $\mathbb{F}_p$ and independent of $T$, the probability that two distinct members of $T$ agree at $x$ is at most $\binom{q+2}{2}/p$."
-/
def paper_claim_shouppmf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ),
    (∀ T ∈ μ.support, T.card ≤ q + 2) →
    ((μ.bind fun T => (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure (T, x)).toOuterMeasure
      {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ u.1 * z.2 + u.2 = w.1 * z.2 + w.2}).toReal ≤
      ((q + 2).choose 2 : ℝ) / p

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime and $q\in\mathbb{N}$. Let $\mu$ be any probability distribution on finite sets of linear polynomials over $\mathbb{F}_p$ whose support consists of sets of at most $q+2$ polynomials. If $T$ is drawn from $\mu$ and $x$ is uniform on $\mathbb{F}_p$ and independent of $T$, the probability that two distinct members of $T$ agree at $x$ is at most $(q+2)^2/(2p)$."
-/
def paper_claim_shouppmfsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ),
    (∀ T ∈ μ.support, T.card ≤ q + 2) →
    ((μ.bind fun T => (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure (T, x)).toOuterMeasure
      {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ u.1 * z.2 + u.2 = w.1 * z.2 + w.2}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime. For every randomized generic algorithm making $q$ queries and every event $E$ on the moves, the guess and the secret, the probabilities of $E$ in the real and in the ideal game differ by at most the probability, in the ideal game, that two distinct polynomials of the simulated table agree at $x$."
@quote: "A randomized generic algorithm with moves in a set $M$ consists of a kernel that, from its own past moves and all oracle replies so far, gives a probability distribution over its next move; a map assigning to each move a query $(i,j,a,b)$; and a kernel that, from all moves and replies, gives a probability distribution over its final guess in $\mathbb{F}_p$. In the real game the secret $x$ is uniform on $\mathbb{F}_p$, the oracle table starts as $(1,x)$, each move's query appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and the algorithm is told, for every earlier entry, whether it equals the new one; the game returns the moves, the guess and $x$. In the ideal game the same algorithm runs against the table of linear polynomials, starting from $(1,X)$, and the secret $x$ is drawn uniformly and independently of the run."
-/
def paper_claim_shoupdist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)),
    |((Paper.realG St Qm Gs q).toOuterMeasure E).toReal -
        ((Paper.idealG St Qm Gs q).toOuterMeasure E).toReal| ≤
      ((Paper.idealG St Qm Gs q).toOuterMeasure
        {z | ∃ u ∈ (Paper.rgSim Qm z.1.1).1, ∃ w ∈ (Paper.rgSim Qm z.1.1).1,
          u ≠ w ∧ u.1 * z.2 + u.2 = w.1 * z.2 + w.2}).toReal

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime. For every randomized generic algorithm making $q$ queries and every event $E$ on the moves, the guess and the secret, the probabilities of $E$ in the real and in the ideal game differ by at most $(q+2)^2/(2p)$."
@quote: "A randomized generic algorithm with moves in a set $M$ consists of a kernel that, from its own past moves and all oracle replies so far, gives a probability distribution over its next move; a map assigning to each move a query $(i,j,a,b)$; and a kernel that, from all moves and replies, gives a probability distribution over its final guess in $\mathbb{F}_p$. In the real game the secret $x$ is uniform on $\mathbb{F}_p$, the oracle table starts as $(1,x)$, each move's query appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and the algorithm is told, for every earlier entry, whether it equals the new one; the game returns the moves, the guess and $x$. In the ideal game the same algorithm runs against the table of linear polynomials, starting from $(1,X)$, and the secret $x$ is drawn uniformly and independently of the run."
-/
def paper_claim_shoupadv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)),
    |((Paper.realG St Qm Gs q).toOuterMeasure E).toReal -
        ((Paper.idealG St Qm Gs q).toOuterMeasure E).toReal| ≤ ((q : ℝ) + 2) ^ 2 / (2 * p)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime. For every randomized generic algorithm making $q$ queries, the probability in the real game that its guess equals the secret $x$ is at most $(q+2)^2/(2p)$."
@quote: "A randomized generic algorithm with moves in a set $M$ consists of a kernel that, from its own past moves and all oracle replies so far, gives a probability distribution over its next move; a map assigning to each move a query $(i,j,a,b)$; and a kernel that, from all moves and replies, gives a probability distribution over its final guess in $\mathbb{F}_p$. In the real game the secret $x$ is uniform on $\mathbb{F}_p$, the oracle table starts as $(1,x)$, each move's query appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and the algorithm is told, for every earlier entry, whether it equals the new one; the game returns the moves, the guess and $x$. In the ideal game the same algorithm runs against the table of linear polynomials, starting from $(1,X)$, and the secret $x$ is drawn uniformly and independently of the run."
-/
def paper_claim_shouprsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ),
    ((Paper.realG St Qm Gs q).toOuterMeasure {z | z.1.2 = z.2}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p)

/--
@paper: paper/a2-formalization.tex
@sha256: b591c530840a12eb7694128d88956220b2a9c2d77b407f7c83e70e3d9c65aa23
@section: Randomized adaptive generic algorithms in the PMF monad
@quote: "Let $p$ be prime. For every randomized generic algorithm making $q$ queries, if the probability in the real game that its guess equals the secret $x$ is at least $\varepsilon\ge0$, then $\sqrt{2p\varepsilon}\le q+2$."
@quote: "A randomized generic algorithm with moves in a set $M$ consists of a kernel that, from its own past moves and all oracle replies so far, gives a probability distribution over its next move; a map assigning to each move a query $(i,j,a,b)$; and a kernel that, from all moves and replies, gives a probability distribution over its final guess in $\mathbb{F}_p$. In the real game the secret $x$ is uniform on $\mathbb{F}_p$, the oracle table starts as $(1,x)$, each move's query appends $aT_i+bT_j$ (an out-of-range handle reads $0$) and the algorithm is told, for every earlier entry, whether it equals the new one; the game returns the moves, the guess and $x$. In the ideal game the same algorithm runs against the table of linear polynomials, starting from $(1,X)$, and the secret $x$ is drawn uniformly and independently of the run."
-/
def paper_claim_shoupsqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ)
    (ε : ℝ), 0 ≤ ε →
    ε ≤ ((Paper.realG St Qm Gs q).toOuterMeasure {z | z.1.2 = z.2}).toReal →
    Real.sqrt (2 * (p : ℝ) * ε) ≤ (q : ℝ) + 2

-- END PAPER TRANSCRIPTION

section Bridge

open Computability Turing WeierstrassCurve WeierstrassCurve.Affine EllipticCurve_y2_x3_x2_12.LiuPass

open scoped Classical

noncomputable section

/-- Repository vocabulary ← paper vocabulary. -/
def toRepo (F : ℕ → Paper.Inst) : ℕ → CurveInstance :=
  fun n => { p := (F n).p, hp := ⟨(F n).prime⟩, good := (F n).good, P := (F n).pt }

/-- Paper vocabulary ← repository vocabulary. -/
def ofRepo (I : ℕ → CurveInstance) : ℕ → Paper.Inst :=
  fun n => { p := (I n).p, prime := (I n).hp.out, good := (I n).good, pt := (I n).P }

/-! ### Copies of the `Set.ncard` rewriting lemmas -/

lemma minDesc_gen_eq_sInf' {F : GenFamily} (n k : ℕ) :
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

lemma invSucc_eq_ncard' {F : GenFamily} (A : Adv F) :
    invSucc F A = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ (A n (k • F.P n)) • F.P n = k • F.P n}.ncard : ℚ) /
        (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold invSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3
  ext k
  simp [GenFamily.gen]

lemma descSucc_eq_ncard' {F : GenFamily} (B : Adv F) :
    descSucc F B = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ B n (k • F.P n) = sInf {m | m • F.P n = k • F.P n}}.ncard
        : ℚ) / (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold descSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3
  ext k
  simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq,
    minDesc_gen_eq_sInf']
  rfl

/-! ### Bridges between the two vocabularies -/

theorem foldr_dbl (l t : List Bool) :
    l.foldr (fun b acc => b :: b :: acc) t = l.flatMap (fun b => [b, b]) ++ t := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem sd_eq (m : ℕ) : Paper.sd m = sdNat m := by
  unfold Paper.sd sdNat
  exact foldr_dbl _ _

theorem ptCode_eq {p : ℕ} [Fact p.Prime] (Q : (Paper.Ecv (ZMod p)).toAffine.Point) :
    Paper.ptCode Q = encPoint Q := by
  rcases Q with _ | @⟨x, y, h⟩
  · rfl
  · simp [Paper.ptCode, encPoint, pointCoords, sd_eq]

theorem inp_eq (F : ℕ → Paper.Inst) (n : ℕ) (Q : Paper.Pts F n) :
    Paper.inp F n Q = advInput (toRepo F) n Q := by
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  have h1 : Paper.ptCode (F n).pt = encPoint (p := (F n).p) (F n).pt := ptCode_eq _
  have h2 : Paper.ptCode Q = encPoint (p := (F n).p) Q := ptCode_eq _
  have h3 := sd_eq (F n).p
  show _ = List.replicate n true ++ false ::
    (sdNat (F n).p ++ encPoint (p := (F n).p) (F n).pt ++ encPoint (p := (F n).p) Q)
  unfold Paper.inp
  rw [h1, h2, h3]

theorem negl_iff (ε : ℕ → ℚ) : Paper.Negl ε ↔ Negligible ε := by
  constructor
  · intro h c
    obtain ⟨N, hN⟩ := h c
    exact ⟨N, fun n hn => by rw [one_div]; exact hN n hn⟩
  · intro h c
    obtain ⟨N, hN⟩ := h c
    exact ⟨N, fun n hn => by have := hN n hn; rw [one_div] at this; exact this⟩

theorem invP_eq (F : ℕ → Paper.Inst) (A : ∀ n, Paper.Pts F n → ℕ) (n : ℕ) :
    Paper.invP F A n = invSucc (curveFamily (toRepo F)) A n :=
  (congrFun (invSucc_eq_ncard' (F := curveFamily (toRepo F)) A) n).symm

theorem descP_eq (F : ℕ → Paper.Inst) (B : ∀ n, Paper.Pts F n → ℕ) (n : ℕ) :
    Paper.descP F B n = descSucc (curveFamily (toRepo F)) B n :=
  (congrFun (descSucc_eq_ncard' (F := curveFamily (toRepo F)) B) n).symm

theorem mem_polyClass (I : ℕ → CurveInstance) (B : Adv (curveFamily I)) :
    (polyClass I).mem B ↔ ∃ A, PolyTimeAdv I A ∧ (B = A ∨ B = LiuPass.reduce _ A) := Iff.rfl

theorem polyAdv_iff (F : ℕ → Paper.Inst) (A : ∀ n, Paper.Pts F n → ℕ) :
    Paper.PolyAdv F A ↔ PolyTimeAdv (toRepo F) A := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun n Q => by rw [← inp_eq]; exact h n Q⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun n Q => by rw [inp_eq]; exact h n Q⟩

theorem incls_iff (F : ℕ → Paper.Inst) (B : ∀ n, Paper.Pts F n → ℕ) :
    Paper.InCls F B ↔ (polyClass (toRepo F)).mem B := by
  rw [mem_polyClass]
  constructor
  · rintro ⟨A, hA, hB⟩
    exact ⟨A, (polyAdv_iff F A).1 hA, hB⟩
  · rintro ⟨A, hA, hB⟩
    exact ⟨A, (polyAdv_iff F A).2 hA, hB⟩

theorem a2_iff (F : ℕ → Paper.Inst) : Paper.A2I F ↔ A2_for (toRepo F) := by
  constructor
  · intro h B hB
    have h1 := h B ((incls_iff F B).2 hB)
    have h2 : Paper.Negl (descSucc (curveFamily (toRepo F)) B) := by
      have e : Paper.descP F B = descSucc (curveFamily (toRepo F)) B :=
        funext (descP_eq F B)
      rw [← e]; exact h1
    exact (negl_iff _).1 h2
  · intro h B hB
    have h1 := h B ((incls_iff F B).1 hB)
    have e : Paper.descP F B = descSucc (curveFamily (toRepo F)) B := funext (descP_eq F B)
    rw [e]
    exact (negl_iff _).2 h1

theorem owi_iff (F : ℕ → Paper.Inst) :
    Paper.OWI F ↔ OneWay (polyClass (toRepo F)) := by
  constructor
  · intro h B hB
    have h1 := h B ((incls_iff F B).2 hB)
    have e : Paper.invP F B = invSucc (curveFamily (toRepo F)) B := funext (invP_eq F B)
    rw [e] at h1
    exact (negl_iff _).1 h1
  · intro h B hB
    have h1 := (negl_iff _).2 (h B ((incls_iff F B).1 hB))
    have e : Paper.invP F B = invSucc (curveFamily (toRepo F)) B := funext (invP_eq F B)
    rw [e]
    exact h1

theorem ow_poly_iff (F : ℕ → Paper.Inst) :
    (∀ A, Paper.PolyAdv F A → Paper.Negl (Paper.invP F A)) ↔
      ∀ A, PolyTimeAdv (toRepo F) A → Negligible (invSucc (curveFamily (toRepo F)) A) := by
  constructor
  · intro h A hA
    have h1 := h A ((polyAdv_iff F A).2 hA)
    have e : Paper.invP F A = invSucc (curveFamily (toRepo F)) A := funext (invP_eq F A)
    rw [e] at h1
    exact (negl_iff _).1 h1
  · intro h A hA
    have h1 := (negl_iff _).2 (h A ((polyAdv_iff F A).1 hA))
    have e : Paper.invP F A = invSucc (curveFamily (toRepo F)) A := funext (invP_eq F A)
    rw [e]
    exact h1

theorem samp_iff (F : ℕ → Paper.Inst) : Paper.Samp F ↔ Samplable (toRepo F) := by
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun n => ?_⟩
    have h1 := h n
    haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
    rw [ptCode_eq (p := (F n).p), sd_eq] at h1
    exact h1
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun n => ?_⟩
    have h1 := h n
    haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
    rw [sd_eq, ptCode_eq (p := (F n).p)]
    exact h1

theorem invSucc_inp (F : ℕ → Paper.Inst) (f : List Bool → List Bool) (n : ℕ) :
    Paper.invP F (fun m Q => decodeNat (f (Paper.inp F m Q))) n =
      invSucc (curveFamily (toRepo F)) (fun m Q => decodeNat (f (advInput (toRepo F) m Q))) n := by
  have hA : (fun m (Q : Paper.Pts F m) => decodeNat (f (Paper.inp F m Q))) =
      (fun m (Q : Paper.Pts F m) => decodeNat (f (advInput (toRepo F) m Q))) := by
    funext m Q
    rw [inp_eq]
  exact (invP_eq F _ n).trans (congrArg (fun A => invSucc (curveFamily (toRepo F)) A n) hA)

theorem core_iff (F : ℕ → Paper.Inst) :
    Paper.CoreP F ↔ ∀ f : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        invSucc (curveFamily (toRepo F)) (fun m Q => decodeNat (f (advInput (toRepo F) m Q))) n ≤
          1 / ((n : ℚ) + 1) ^ c := by
  unfold Paper.CoreP
  refine forall_congr' fun f => imp_congr Iff.rfl (forall_congr' fun c =>
    exists_congr fun N => forall_congr' fun n => imp_congr Iff.rfl ?_)
  have e := invSucc_inp F f n
  rw [one_div]
  exact ⟨fun h => e.symm.le.trans h, fun h => e.le.trans h⟩

theorem exists_family (Pr : (ℕ → CurveInstance) → Prop) :
    (∃ F : ℕ → Paper.Inst, Pr (toRepo F)) ↔ ∃ I : ℕ → CurveInstance, Pr I :=
  ⟨fun ⟨F, h⟩ => ⟨toRepo F, h⟩, fun ⟨I, h⟩ => ⟨ofRepo I, h⟩⟩

theorem e1 : (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.A2I F) ↔ A2_faithful :=
  (exists_congr fun F => and_congr (samp_iff F) (a2_iff F)).trans
    (exists_family (fun I => Samplable I ∧ A2_for I))

theorem e2 : (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.CoreP F) ↔
    ∃ I : ℕ → CurveInstance, Samplable I ∧
      ∀ f : List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) →
        ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
          invSucc (curveFamily I) (fun m Q => decodeNat (f (advInput I m Q))) n ≤
            1 / ((n : ℚ) + 1) ^ c :=
  (exists_congr fun F => and_congr (samp_iff F) (core_iff F)).trans
    (exists_family (fun I => Samplable I ∧ ∀ f : List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) →
        ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
          invSucc (curveFamily I) (fun m Q => decodeNat (f (advInput I m Q))) n ≤
            1 / ((n : ℚ) + 1) ^ c))

theorem e3 : (∃ F : ℕ → Paper.Inst, Paper.Samp F ∧ Paper.OWI F) ↔
    ∃ I : ℕ → CurveInstance, Samplable I ∧ OneWay (polyClass I) :=
  (exists_congr fun F => and_congr (samp_iff F) (owi_iff F)).trans
    (exists_family (fun I => Samplable I ∧ OneWay (polyClass I)))

end

end Bridge

section Entries

open Computability Turing WeierstrassCurve WeierstrassCurve.Affine EllipticCurve_y2_x3_x2_12.LiuPass

open scoped Classical

noncomputable section

/-- `7` is prime (local instance, used only by the `seven` entry). -/
local instance fact_prime_seven_sem : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Repository statement of `A2_for_iff_oneWay_poly`. -/
def formal_claim_iffpoly : Prop :=
  ∀ I : ℕ → CurveInstance,
    A2_for I ↔ ∀ A, PolyTimeAdv I A → Negligible (invSucc (curveFamily I) A)

theorem intended_correspondence_iffpoly : formal_claim_iffpoly ↔ paper_claim_iffpoly := by
  unfold formal_claim_iffpoly paper_claim_iffpoly
  constructor
  · intro h F
    exact (a2_iff F).trans ((h (toRepo F)).trans (ow_poly_iff F).symm)
  · intro h I
    exact (a2_iff (ofRepo I)).symm.trans ((h (ofRepo I)).trans (ow_poly_iff (ofRepo I)))

/-- The paper's statement of `A2_for_iff_oneWay_poly`, obtained from the repository theorem only through the
correspondence. -/
theorem A2_for_iff_oneWay_poly_locked : paper_claim_iffpoly :=
  (intended_correspondence_iffpoly).mp EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_iff_oneWay_poly

/-- Repository statement of `A2_for_iff_oneWay`. -/
def formal_claim_iffow : Prop :=
  ∀ I : ℕ → CurveInstance, A2_for I ↔ OneWay (polyClass I)

theorem intended_correspondence_iffow : formal_claim_iffow ↔ paper_claim_iffow := by
  unfold formal_claim_iffow paper_claim_iffow
  constructor
  · intro h F
    exact (a2_iff F).trans ((h (toRepo F)).trans (owi_iff F).symm)
  · intro h I
    exact (a2_iff (ofRepo I)).symm.trans ((h (ofRepo I)).trans (owi_iff (ofRepo I)))

/-- The paper's statement of `A2_for_iff_oneWay`, obtained from the repository theorem only through the
correspondence. -/
theorem A2_for_iff_oneWay_locked : paper_claim_iffow :=
  (intended_correspondence_iffow).mp EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_iff_oneWay

/-- Repository statement of `A2_faithful_iff_core`. -/
def formal_claim_iffcore : Prop :=
  A2_faithful ↔ ∃ I : ℕ → CurveInstance, Samplable I ∧
      ∀ f : List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) →
        ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
          invSucc (curveFamily I) (fun m Q => decodeNat (f (advInput I m Q))) n ≤
            1 / ((n : ℚ) + 1) ^ c

theorem intended_correspondence_iffcore : formal_claim_iffcore ↔ paper_claim_iffcore := by
  unfold formal_claim_iffcore paper_claim_iffcore
  constructor
  · intro h
    exact e1.trans (h.trans e2.symm)
  · intro h
    exact e1.symm.trans (h.trans e2)

/-- The paper's statement of `A2_faithful_iff_core`, obtained from the repository theorem only through the
correspondence. -/
theorem A2_faithful_iff_core_locked : paper_claim_iffcore :=
  (intended_correspondence_iffcore).mp EllipticCurve_y2_x3_x2_12.LiuPass.A2_faithful_iff_core

/-- Repository statement of `oneWay_of_A2_faithful`. -/
def formal_claim_owfaith : Prop :=
  A2_faithful → ∃ I : ℕ → CurveInstance, Samplable I ∧ OneWay (polyClass I)

theorem intended_correspondence_owfaith : formal_claim_owfaith ↔ paper_claim_owfaith := by
  unfold formal_claim_owfaith paper_claim_owfaith
  constructor
  · intro h hp
    exact e3.2 (h (e1.1 hp))
  · intro h hf
    exact e3.1 (h (e1.2 hf))

/-- The paper's statement of `oneWay_of_A2_faithful`, obtained from the repository theorem only through the
correspondence. -/
theorem oneWay_of_A2_faithful_locked : paper_claim_owfaith :=
  (intended_correspondence_owfaith).mp EllipticCurve_y2_x3_x2_12.LiuPass.oneWay_of_A2_faithful

/-- Repository statement of `zero_mem_polyClass`. -/
def formal_claim_zeromem : Prop :=
  ∀ I : ℕ → CurveInstance, (polyClass I).mem (fun _ _ => 0)

theorem intended_correspondence_zeromem : formal_claim_zeromem ↔ paper_claim_zeromem := by
  unfold formal_claim_zeromem paper_claim_zeromem
  constructor
  · intro h F
    exact (incls_iff F _).2 (h (toRepo F))
  · intro h I
    exact (incls_iff (ofRepo I) _).1 (h (ofRepo I))

/-- The paper's statement of `zero_mem_polyClass`, obtained from the repository theorem only through the
correspondence. -/
theorem zero_mem_polyClass_locked : paper_claim_zeromem :=
  (intended_correspondence_zeromem).mp EllipticCurve_y2_x3_x2_12.LiuPass.zero_mem_polyClass

/-- Repository statement of `polyClass_nonempty`. -/
def formal_claim_nonempty : Prop :=
  ∀ I : ℕ → CurveInstance, ∃ B, (polyClass I).mem B

theorem intended_correspondence_nonempty : formal_claim_nonempty ↔ paper_claim_nonempty := by
  unfold formal_claim_nonempty paper_claim_nonempty
  constructor
  · intro h F
    obtain ⟨B, hB⟩ := h (toRepo F)
    exact ⟨B, (incls_iff F B).2 hB⟩
  · intro h I
    obtain ⟨B, hB⟩ := h (ofRepo I)
    exact ⟨B, (incls_iff (ofRepo I) B).1 hB⟩

/-- The paper's statement of `polyClass_nonempty`, obtained from the repository theorem only through the
correspondence. -/
theorem polyClass_nonempty_locked : paper_claim_nonempty :=
  (intended_correspondence_nonempty).mp EllipticCurve_y2_x3_x2_12.LiuPass.polyClass_nonempty

/-- Repository statement of `descSucc_zero`. -/
def formal_claim_descz : Prop :=
  ∀ (F : GenFamily) (n : ℕ), descSucc F (fun _ _ => 0) n = 1 / (F.ord n : ℚ)

theorem intended_correspondence_descz : formal_claim_descz ↔ paper_claim_descz := by
  unfold formal_claim_descz paper_claim_descz
  constructor
  · intro h G inst P hP n
    let F : GenFamily := { G := G, grp := inst, P := P, finOrd := hP }
    have h1 := h F n
    rw [congrFun (descSucc_eq_ncard' (F := F) (fun _ _ => 0)) n] at h1
    exact h1
  · intro h F n
    have h1 := h F.G F.P F.finOrd n
    rw [congrFun (descSucc_eq_ncard' (F := F) (fun _ _ => 0)) n]
    exact h1

/-- The paper's statement of `descSucc_zero`, obtained from the repository theorem only through the
correspondence. -/
theorem descSucc_zero_locked : paper_claim_descz :=
  (intended_correspondence_descz).mp EllipticCurve_y2_x3_x2_12.LiuPass.descSucc_zero

/-- Repository statement of `A2_for_negligible_inv_ord`. -/
def formal_claim_negl : Prop :=
  ∀ I : ℕ → CurveInstance, A2_for I → Negligible (fun n => 1 / ((curveFamily I).ord n : ℚ))

theorem intended_correspondence_negl : formal_claim_negl ↔ paper_claim_negl := by
  unfold formal_claim_negl paper_claim_negl
  constructor
  · intro h F hA
    exact (negl_iff _).2 (h (toRepo F) ((a2_iff F).1 hA))
  · intro h I hA
    exact (negl_iff _).1 (h (ofRepo I) ((a2_iff (ofRepo I)).2 hA))

/-- The paper's statement of `A2_for_negligible_inv_ord`, obtained from the repository theorem only through the
correspondence. -/
theorem A2_for_negligible_inv_ord_locked : paper_claim_negl :=
  (intended_correspondence_negl).mp EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_negligible_inv_ord

/-- Repository statement of `not_A2_for_of_bounded`. -/
def formal_claim_bounded : Prop :=
  ∀ (I : ℕ → CurveInstance) (M : ℕ), (∀ n, (curveFamily I).ord n ≤ M) → ¬ A2_for I

theorem intended_correspondence_bounded : formal_claim_bounded ↔ paper_claim_bounded := by
  unfold formal_claim_bounded paper_claim_bounded
  constructor
  · intro h F M hM hA
    exact h (toRepo F) M hM ((a2_iff F).1 hA)
  · intro h I M hM hA
    exact h (ofRepo I) M hM ((a2_iff (ofRepo I)).2 hA)

/-- The paper's statement of `not_A2_for_of_bounded`, obtained from the repository theorem only through the
correspondence. -/
theorem not_A2_for_of_bounded_locked : paper_claim_bounded :=
  (intended_correspondence_bounded).mp EllipticCurve_y2_x3_x2_12.LiuPass.not_A2_for_of_bounded

/-- Repository statement of `not_A2_for_seven`. -/
def formal_claim_seven : Prop :=
  ¬ A2_for (fun _ => instanceSeven)

theorem intended_correspondence_seven : formal_claim_seven ↔ paper_claim_seven := by
  unfold formal_claim_seven paper_claim_seven
  constructor
  · intro hf
    refine ⟨nonsingular_two_zero (F := ZMod 7) (by decide), ?_⟩
    intro hA
    have h1 := (a2_iff _).1 hA
    exact hf h1
  · rintro ⟨h, hn⟩ hA
    exact hn ((a2_iff _).2 hA)

/-- The paper's statement of `not_A2_for_seven`, obtained from the repository theorem only through the
correspondence. -/
theorem not_A2_for_seven_locked : paper_claim_seven :=
  (intended_correspondence_seven).mp EllipticCurve_y2_x3_x2_12.LiuPass.not_A2_for_seven


/-! ### Follow-up modules (`A2Follow`) and the blind class: formal claims, correspondences, locked theorems -/

section Follow

open EllipticCurve_y2_x3_x2_12.A2Follow

/-- Bridge: the paper's codec is the repository's `BitCodec`. -/
def toBitCodec {n : ℕ} (c : Paper.Codec n) : BitCodec n :=
  { encode := c.enc, decode := c.dec, encode_length := c.len, decode_encode := c.dec_enc,
    encode_injective := c.inj }

/-- Bridge: the repository's `BitCodec` is the paper's codec. -/
def ofBitCodec {n : ℕ} (c : BitCodec n) : Paper.Codec n :=
  { enc := c.encode, dec := c.decode, len := c.encode_length, dec_enc := c.decode_encode,
    inj := c.encode_injective }

theorem impl_iff {n m : ℕ} (cn : Paper.Codec n) (cm : Paper.Codec m) (g : List Bool → List Bool)
    (h : Fin (2 ^ n) → Fin (2 ^ m)) :
    Paper.Impl cn cm g h ↔ ImplementsOnBits (toBitCodec cn) (toBitCodec cm) g h := by
  constructor
  · intro H x; exact H x
  · intro H x; exact H x

theorem impl_iff' {n m : ℕ} (cn : BitCodec n) (cm : BitCodec m) (g : List Bool → List Bool)
    (h : Fin (2 ^ n) → Fin (2 ^ m)) :
    ImplementsOnBits cn cm g h ↔ Paper.Impl (ofBitCodec cn) (ofBitCodec cm) g h := by
  constructor
  · intro H x; exact H x
  · intro H x; exact H x

theorem polyComp_iff : Paper.PolyComp ↔ PolyTimeComp := by
  constructor
  · intro H α β γ ea eb ec f g hf hg; exact H ea eb ec f g hf hg
  · intro H α β γ ea eb ec f g hf hg; exact H ea eb ec f g hf hg

theorem polySelfEq_iff : Paper.PolySelfEq ↔ PolyTimeSelfEq := by
  constructor
  · intro H h hh; exact H h hh
  · intro H h hh; exact H h hh

theorem card_subtype_eq {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    (Fintype.card {a : α // P a} : ℚ) = ((Finset.univ.filter P).card : ℚ) := by
  rw [Fintype.card_subtype]

theorem card_fin_pow (n : ℕ) : ((Fintype.card (Fin (2 ^ n)) : ℕ) : ℚ) = (2 : ℚ) ^ n := by
  simp

/-- Repository statement of `card_KtCompressible_le`. -/
def formal_claim_pigeon : Prop :=
  ∀ {m s : ℕ} (M : KtWitness m s), (KtCompressible M).card ≤ 2 ^ s

theorem intended_correspondence_pigeon : formal_claim_pigeon ↔ paper_claim_pigeon := by
  unfold formal_claim_pigeon paper_claim_pigeon
  constructor
  · intro h m s M
    have e : Set.range M = ↑(KtCompressible (⟨M⟩ : KtWitness m s)) := by
      ext x; simp [KtCompressible]
    rw [e, Set.ncard_coe_finset]
    exact h ⟨M⟩
  · intro h m s M
    have e : Set.range M.decomp = ↑(KtCompressible M) := by
      ext x; simp [KtCompressible]
    have := h m s M.decomp
    rw [e, Set.ncard_coe_finset] at this
    exact this

/-- The paper's statement of `card_KtCompressible_le`, obtained from the repository theorem only through
the correspondence. -/
theorem card_KtCompressible_le_locked : paper_claim_pigeon :=
  (intended_correspondence_pigeon).mp @EllipticCurve_y2_x3_x2_12.A2Follow.card_KtCompressible_le

/-- Repository statement of `uniform_inversion_bound`. -/
def formal_claim_unifbound : Prop :=
  ∀ {n m : ℕ} (G : Bits n → Bits m) (f : Bits m → Bits n),
    ((Finset.univ.filter (fun y => G (f y) = y)).card : ℚ) / (2 ^ m : ℚ) ≤
      (2 ^ n : ℚ) / (2 ^ m : ℚ)

theorem intended_correspondence_unifbound : formal_claim_unifbound ↔ paper_claim_unifbound := by
  unfold formal_claim_unifbound paper_claim_unifbound
  constructor
  · intro h n m G f
    rw [card_subtype_eq]
    exact h G f
  · intro h n m G f
    have := h n m G f
    rw [card_subtype_eq] at this
    exact this

theorem uniform_inversion_bound_locked : paper_claim_unifbound :=
  (intended_correspondence_unifbound).mp @EllipticCurve_y2_x3_x2_12.A2Follow.uniform_inversion_bound

/-- Repository statement of `inverter_gives_distinguisher_advantage`. -/
def formal_claim_advantage : Prop :=
  ∀ {n m : ℕ} (G : Bits n → Bits m) (f : Bits m → Bits n) (ε : ℚ),
    ε ≤ ((Finset.univ.filter (fun x : Bits n => G (f (G x)) = G x)).card : ℚ) / (2 ^ n : ℚ) →
    ε - (2 ^ n : ℚ) / (2 ^ m : ℚ) ≤
      (((Finset.univ.filter (fun x : Bits n => G (f (G x)) = G x)).card : ℚ) / (2 ^ n : ℚ)) -
      (((Finset.univ.filter (fun y : Bits m => G (f y) = y)).card : ℚ) / (2 ^ m : ℚ))

theorem intended_correspondence_advantage :
    formal_claim_advantage ↔ paper_claim_advantage := by
  unfold formal_claim_advantage paper_claim_advantage
  constructor
  · intro h n m G f ε hε
    rw [card_subtype_eq, card_subtype_eq]
    rw [card_subtype_eq] at hε
    exact h G f ε hε
  · intro h n m G f ε hε
    have := h n m G f ε (by rw [card_subtype_eq]; exact hε)
    rw [card_subtype_eq, card_subtype_eq] at this
    exact this

theorem inverter_gives_distinguisher_advantage_locked : paper_claim_advantage :=
  (intended_correspondence_advantage).mp @EllipticCurve_y2_x3_x2_12.A2Follow.inverter_gives_distinguisher_advantage

/-- Repository statement of `distinguisher_matches_bits`. -/
def formal_claim_adequacy : Prop :=
  ∀ {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m) {G_tm f_tm : List Bool → List Bool}
    {G_bits : Bits n → Bits m} {f_bits : Bits m → Bits n},
    ImplementsOnBits Cₙ Cₘ G_tm G_bits → ImplementsOnBits Cₘ Cₙ f_tm f_bits →
    ∀ y : Bits m, decide (G_tm (f_tm (Cₘ.encode y)) = Cₘ.encode y) = true ↔ G_bits (f_bits y) = y

theorem intended_correspondence_adequacy : formal_claim_adequacy ↔ paper_claim_adequacy := by
  unfold formal_claim_adequacy paper_claim_adequacy
  constructor
  · intro h n m cn cm Gt ft G f hG hf y
    exact h (toBitCodec cn) (toBitCodec cm) ((impl_iff cn cm Gt G).1 hG)
      ((impl_iff cm cn ft f).1 hf) y
  · intro h n m Cn Cm Gt ft G f hG hf y
    exact h n m (ofBitCodec Cn) (ofBitCodec Cm) Gt ft G f ((impl_iff' Cn Cm Gt G).1 hG)
      ((impl_iff' Cm Cn ft f).1 hf) y

theorem distinguisher_matches_bits_locked : paper_claim_adequacy :=
  (intended_correspondence_adequacy).mp @EllipticCurve_y2_x3_x2_12.A2Follow.distinguisher_matches_bits

/-- Repository statement of `distinguisher_is_polytime`. -/
def formal_claim_distpoly : Prop :=
  PolyTimeComp → PolyTimeSelfEq → ∀ G f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool G) →
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool f) →
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun y => decide (G (f y) = y)))

theorem intended_correspondence_distpoly : formal_claim_distpoly ↔ paper_claim_distpoly := by
  unfold formal_claim_distpoly paper_claim_distpoly
  constructor
  · intro h hc hs G f hG hf
    exact h (polyComp_iff.1 hc) (polySelfEq_iff.1 hs) G f hG hf
  · intro h hc hs G f hG hf
    exact h (polyComp_iff.2 hc) (polySelfEq_iff.2 hs) G f hG hf

theorem distinguisher_is_polytime_locked : paper_claim_distpoly :=
  (intended_correspondence_distpoly).mp @EllipticCurve_y2_x3_x2_12.A2Follow.distinguisher_is_polytime

/-- Repository statement of `full_prg_distinguisher_reduction`. -/
def formal_claim_fullred : Prop :=
  PolyTimeComp → PolyTimeSelfEq →
  ∀ {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m) {G_tm f_tm : List Bool → List Bool}
    {G_bits : Bits n → Bits m} {f_bits : Bits m → Bits n},
    ImplementsOnBits Cₙ Cₘ G_tm G_bits → ImplementsOnBits Cₘ Cₙ f_tm f_bits →
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool G_tm) →
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool f_tm) →
    ∀ ε : ℚ,
      ε ≤ ((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
        (2 ^ n : ℚ) →
      ∃ D : List Bool → Bool,
        Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool D) ∧
        (∀ y : Bits m, D (Cₘ.encode y) = true ↔ G_bits (f_bits y) = y) ∧
        ε - (2 ^ n : ℚ) / (2 ^ m : ℚ) ≤
          (((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
            (2 ^ n : ℚ)) -
          (((Finset.univ.filter (fun y : Bits m => G_bits (f_bits y) = y)).card : ℚ) /
            (2 ^ m : ℚ))

theorem intended_correspondence_fullred : formal_claim_fullred ↔ paper_claim_fullred := by
  unfold formal_claim_fullred paper_claim_fullred
  constructor
  · intro h hc hs n m cn cm Gt ft G f hG hf hGp hfp ε hε
    rw [card_subtype_eq] at hε
    obtain ⟨D, hD, hD1, hD2⟩ := h (polyComp_iff.1 hc) (polySelfEq_iff.1 hs) (toBitCodec cn)
      (toBitCodec cm) ((impl_iff cn cm Gt G).1 hG) ((impl_iff cm cn ft f).1 hf) hGp hfp ε hε
    refine ⟨D, hD, hD1, ?_⟩
    rw [card_subtype_eq, card_subtype_eq]
    exact hD2
  · intro h hc hs n m Cn Cm Gt ft G f hG hf hGp hfp ε hε
    obtain ⟨D, hD, hD1, hD2⟩ := h (polyComp_iff.2 hc) (polySelfEq_iff.2 hs) n m (ofBitCodec Cn)
      (ofBitCodec Cm) Gt ft G f ((impl_iff' Cn Cm Gt G).1 hG) ((impl_iff' Cm Cn ft f).1 hf) hGp hfp
      ε (by rw [card_subtype_eq]; exact hε)
    refine ⟨D, hD, hD1, ?_⟩
    rw [card_subtype_eq, card_subtype_eq] at hD2
    exact hD2

theorem full_prg_distinguisher_reduction_locked : paper_claim_fullred :=
  (intended_correspondence_fullred).mp @EllipticCurve_y2_x3_x2_12.A2Follow.full_prg_distinguisher_reduction

/-- Bridge: a paper instance as a repository curve instance. -/
def toCI (I : Paper.Inst) : CurveInstance :=
  { p := I.p, hp := ⟨I.prime⟩, good := I.good, P := I.pt }

/-- Bridge: a repository curve instance as a paper instance. -/
def ofCI (I : CurveInstance) : Paper.Inst :=
  { p := I.p, prime := I.hp.out, good := I.good, pt := I.P }

/-- Repository statement of `curve_blinding_bijective`. -/
def formal_claim_blindbij : Prop :=
  ∀ (I : CurveInstance) (y : AddSubgroup.zmultiples I.P),
    Function.Bijective (blindMap (N := addOrderOf I.P) I.P y)

theorem intended_correspondence_blindbij : formal_claim_blindbij ↔ paper_claim_blindbij := by
  unfold formal_claim_blindbij paper_claim_blindbij
  constructor
  · intro h I
    haveI : Fact I.p.Prime := ⟨I.prime⟩
    intro y hy
    have hb := h (toCI I) ⟨y, hy⟩
    refine ⟨fun r => (blindMap (N := addOrderOf I.pt) I.pt ⟨y, hy⟩ r).2, ?_, ?_⟩
    · intro r₁ r₂ hr
      apply hb.1
      exact Subtype.ext hr
    · intro z hz
      obtain ⟨r, hr⟩ := hb.2 ⟨z, hz⟩
      exact ⟨r, congrArg Subtype.val hr⟩
  · intro h I y
    obtain ⟨hmem, hinj, hsurj⟩ := h (ofCI I) y.1 y.2
    constructor
    · intro r₁ r₂ hr
      exact hinj (congrArg Subtype.val hr)
    · rintro ⟨z, hz⟩
      obtain ⟨r, hr⟩ := hsurj z hz
      exact ⟨r, Subtype.ext hr⟩

theorem curve_blinding_bijective_locked : paper_claim_blindbij :=
  (intended_correspondence_blindbij).mp EllipticCurve_y2_x3_x2_12.A2Follow.curve_blinding_bijective

/-- Repository statement of `curve_blinding_uniform`. -/
def formal_claim_blinduni : Prop :=
  ∀ (I : CurveInstance) (y z : AddSubgroup.zmultiples I.P),
    ∃! r : ZMod (addOrderOf I.P), blindMap I.P y r = z

theorem intended_correspondence_blinduni : formal_claim_blinduni ↔ paper_claim_blinduni := by
  unfold formal_claim_blinduni paper_claim_blinduni
  constructor
  · intro h I y hy z hz
    haveI : Fact I.p.Prime := ⟨I.prime⟩
    obtain ⟨r, hr, hu⟩ := h (toCI I) ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨r, congrArg Subtype.val hr, fun s hs => hu s (Subtype.ext hs)⟩
  · intro h I y z
    obtain ⟨r, hr, hu⟩ := h (ofCI I) y.1 y.2 z.1 z.2
    exact ⟨r, Subtype.ext hr, fun s hs => hu s (congrArg Subtype.val hs)⟩

theorem curve_blinding_uniform_locked : paper_claim_blinduni :=
  (intended_correspondence_blinduni).mp EllipticCurve_y2_x3_x2_12.A2Follow.curve_blinding_uniform

/-- Repository statement of `card_collisions_pair_le_one`. -/
def formal_claim_collpair : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p), u ≠ v →
    (Finset.univ.filter (fun s : ZMod p => u.1 * s + u.2 = v.1 * s + v.2)).card ≤ 1

theorem intended_correspondence_collpair : formal_claim_collpair ↔ paper_claim_collpair := by
  unfold formal_claim_collpair paper_claim_collpair
  constructor
  · intro h p _ u v huv
    have e : {s : ZMod p | u.1 * s + u.2 = v.1 * s + v.2} =
        ↑(Finset.univ.filter (fun s : ZMod p => u.1 * s + u.2 = v.1 * s + v.2)) := by
      ext s; simp
    rw [e, Set.ncard_coe_finset]
    exact h p u v huv
  · intro h p _ u v huv
    have e : {s : ZMod p | u.1 * s + u.2 = v.1 * s + v.2} =
        ↑(Finset.univ.filter (fun s : ZMod p => u.1 * s + u.2 = v.1 * s + v.2)) := by
      ext s; simp
    have := h p u v huv
    rw [e, Set.ncard_coe_finset] at this
    exact this

theorem card_collisions_pair_le_one_locked : paper_claim_collpair :=
  (intended_correspondence_collpair).mp @EllipticCurve_y2_x3_x2_12.A2Follow.GGM.card_collisions_pair_le_one

/-- Repository statement of `card_BadSecrets_le`. -/
def formal_claim_badsec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin q → ZMod p × ZMod p),
    (GGM.BadSecrets L).card ≤ q * (q - 1)

theorem badSecrets_set_eq (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin q → ZMod p × ZMod p) :
    {s : ZMod p | ∃ i j, i ≠ j ∧ L i ≠ L j ∧
      (L i).1 * s + (L i).2 = (L j).1 * s + (L j).2} = ↑(GGM.BadSecrets L) := by
  ext s
  simp only [GGM.BadSecrets, Set.mem_setOf_eq, Finset.coe_biUnion, Finset.coe_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hL, hs⟩
    exact ⟨i, j, ⟨hij, hL⟩, hs⟩
  · rintro ⟨i, j, ⟨hij, hL⟩, hs⟩
    exact ⟨i, j, hij, hL, hs⟩

theorem intended_correspondence_badsec : formal_claim_badsec ↔ paper_claim_badsec := by
  unfold formal_claim_badsec paper_claim_badsec
  constructor
  · intro h p _ q L
    rw [badSecrets_set_eq, Set.ncard_coe_finset]
    exact h p q L
  · intro h p _ q L
    have := h p q L
    rw [badSecrets_set_eq, Set.ncard_coe_finset] at this
    exact this

theorem card_BadSecrets_le_locked : paper_claim_badsec :=
  (intended_correspondence_badsec).mp @EllipticCurve_y2_x3_x2_12.A2Follow.GGM.card_BadSecrets_le

theorem cast_mul_pred (q : ℕ) : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  cases q with
  | zero => simp
  | succ k => simp

/-- Repository statement of `sqrt_query_bound`. -/
def formal_claim_sqrtq : Prop :=
  ∀ (p q : ℕ), 0 < p → (1 : ℝ) / 2 ≤ ((q * (q - 1) : ℕ) : ℝ) / p →
    Real.sqrt ((p : ℝ) / 2) ≤ q

theorem intended_correspondence_sqrtq : formal_claim_sqrtq ↔ paper_claim_sqrtq := by
  unfold formal_claim_sqrtq paper_claim_sqrtq
  constructor
  · intro h p q hp hq
    rw [← cast_mul_pred] at hq
    exact h p q hp hq
  · intro h p q hp hq
    rw [cast_mul_pred] at hq
    exact h p q hp hq

theorem sqrt_query_bound_locked : paper_claim_sqrtq :=
  (intended_correspondence_sqrtq).mp EllipticCurve_y2_x3_x2_12.A2Follow.sqrt_query_bound

/-- Repository statement of `exp_query_bound`. -/
def formal_claim_expq : Prop :=
  ∀ (n p q : ℕ), 0 < p → 2 ^ n ≤ p → (1 : ℝ) / 2 ≤ ((q * (q - 1) : ℕ) : ℝ) / p →
    2 ^ (n / 2 - 1) ≤ q

theorem intended_correspondence_expq : formal_claim_expq ↔ paper_claim_expq := by
  unfold formal_claim_expq paper_claim_expq
  constructor
  · intro h n p q hp hpn hq
    rw [← cast_mul_pred] at hq
    exact h n p q hp hpn hq
  · intro h n p q hp hpn hq
    rw [cast_mul_pred] at hq
    exact h n p q hp hpn hq

theorem exp_query_bound_locked : paper_claim_expq :=
  (intended_correspondence_expq).mp EllipticCurve_y2_x3_x2_12.A2Follow.exp_query_bound

end Follow

section Shoup

open EllipticCurve_y2_x3_x2_12.A2Follow EllipticCurve_y2_x3_x2_12.A2Follow.Shoup

/-- Bridge: the uniform probability of a finite set of secrets is its size divided by `p`. -/
theorem shoup_uniform_toReal (p : ℕ) [Fact p.Prime] (s : Set (ZMod p)) :
    ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure s).toReal = (s.ncard : ℝ) / p := by
  classical
  have hs : s = ((s.toFinset : Finset (ZMod p)) : Set (ZMod p)) := by simp
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply, Set.ncard_coe_finset]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, ZMod.card]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Bridge: the repository's real experiment is the paper's experiment. -/
theorem shoup_realRun_eq (p : ℕ) [Fact p.Prime] (Q : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p)
    (G : List (List Bool) → ZMod p) (x : ZMod p) (k : ℕ) :
    Shoup.realRun ⟨Q, G⟩ x k = Paper.ggmRun Q x k := by
  induction k with
  | zero => simp [Shoup.realRun, Shoup.run, Shoup.push, Shoup.answer, Paper.ggmRun]
  | succ k ih =>
    simp only [Shoup.realRun] at ih ⊢
    simp only [Shoup.run, Shoup.push, Shoup.answer, Paper.ggmRun, ih]

/-- Repository statement of `linear_forms_agree_le_one`. -/
def formal_claim_shoupa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p), u ≠ v →
    (Finset.univ.filter (fun x : ZMod p => Shoup.ev x u = Shoup.ev x v)).card ≤ 1

theorem intended_correspondence_shoupa : formal_claim_shoupa ↔ paper_claim_shoupa := by
  unfold formal_claim_shoupa paper_claim_shoupa
  constructor
  · intro h p _ a b c d hne x y hx hy
    have hc := h p (a, b) (c, d) hne
    rw [Finset.card_le_one] at hc
    exact hc x (by simp [Shoup.ev, hx]) y (by simp [Shoup.ev, hy])
  · intro h p _ u v hne
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Shoup.ev] at hx hy
    exact h p u.1 u.2 v.1 v.2 (by simpa using hne) x y hx hy

theorem linear_forms_agree_le_one_locked : paper_claim_shoupa :=
  (intended_correspondence_shoupa).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.linear_forms_agree_le_one

theorem shoup_collision_set_eq (p : ℕ) [Fact p.Prime] (m : ℕ) (L : Fin m → ZMod p × ZMod p) :
    {x : ZMod p | ∃ i j : Fin m, i < j ∧ L i ≠ L j ∧
      (L i).1 * x + (L i).2 = (L j).1 * x + (L j).2} = ↑(Shoup.collisionSecrets L) := by
  ext x
  simp [Shoup.collisionSecrets, Shoup.ev]

/-- Repository statement of `card_collisionSecrets_le`. -/
def formal_claim_shoupb : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (L : Fin m → ZMod p × ZMod p),
    (Shoup.collisionSecrets L).card ≤ m.choose 2

theorem intended_correspondence_shoupb : formal_claim_shoupb ↔ paper_claim_shoupb := by
  unfold formal_claim_shoupb paper_claim_shoupb
  constructor
  · intro h p _ m L
    rw [shoup_collision_set_eq, Set.ncard_coe_finset]
    exact h p m L
  · intro h p _ m L
    have := h p m L
    rw [shoup_collision_set_eq, Set.ncard_coe_finset] at this
    exact this

theorem card_collisionSecrets_le_locked : paper_claim_shoupb :=
  (intended_correspondence_shoupb).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.card_collisionSecrets_le

/-- Repository statement of `prob_collision_le_sq`. -/
def formal_claim_shoupc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin (q + 2) → ZMod p × ZMod p),
    ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {x | ∃ i j : Fin (q + 2), i < j ∧ L i ≠ L j ∧ Shoup.ev x (L i) = Shoup.ev x (L j)}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p)

theorem intended_correspondence_shoupc : formal_claim_shoupc ↔ paper_claim_shoupc := by
  unfold formal_claim_shoupc paper_claim_shoupc
  have e : ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (L : Fin (q + 2) → ZMod p × ZMod p),
      {x | ∃ i j : Fin (q + 2), i < j ∧ L i ≠ L j ∧ Shoup.ev x (L i) = Shoup.ev x (L j)} =
      {x : ZMod p | ∃ i j : Fin (q + 2), i < j ∧ L i ≠ L j ∧
        (L i).1 * x + (L i).2 = (L j).1 * x + (L j).2} := by
    intro p _ q L
    simp only [Shoup.ev]
  constructor
  · intro h p _ q L
    have := h p q L
    rwa [e, shoup_uniform_toReal] at this
  · intro h p _ q L
    rw [e, shoup_uniform_toReal]
    exact h p q L

theorem prob_collision_le_sq_locked : paper_claim_shoupc :=
  (intended_correspondence_shoupc).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_collision_le_sq

theorem shoup_success_set_eq (p : ℕ) [Fact p.Prime] (Q : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p)
    (G : List (List Bool) → ZMod p) (q : ℕ) :
    {x | Shoup.output ⟨Q, G⟩ x q = x} = {x : ZMod p | G (Paper.ggmRun Q x q).2 = x} := by
  ext x
  simp only [Set.mem_setOf_eq, Shoup.output, shoup_realRun_eq]

/-- Repository statement of `prob_dlog_success_le`. -/
def formal_claim_shoupd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Shoup.GenericAlg p) (q : ℕ),
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | Shoup.output A x q = x} ≤
      (((q + 2).choose 2 + 1 : ℕ) : ENNReal) / p

theorem intended_correspondence_shoupd : formal_claim_shoupd ↔ paper_claim_shoupd := by
  unfold formal_claim_shoupd paper_claim_shoupd
  constructor
  · intro h p _ Q G q
    have h1 := h p ⟨Q, G⟩ q
    have hfin : ((((q + 2).choose 2 + 1 : ℕ)) : ENNReal) / p ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin h1) hfin).mpr h1
    rw [shoup_uniform_toReal, shoup_success_set_eq, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h2
    push_cast at h2
    exact h2
  · intro h p _ A q
    obtain ⟨Q, G⟩ := A
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have h1 := h p Q G q
    rw [div_le_div_iff_of_pos_right hp] at h1
    have hn : {x : ZMod p | G (Paper.ggmRun Q x q).2 = x}.ncard ≤ (q + 2).choose 2 + 1 := by
      exact_mod_cast h1
    classical
    rw [shoup_success_set_eq]
    have hs : {x : ZMod p | G (Paper.ggmRun Q x q).2 = x} =
        (({x : ZMod p | G (Paper.ggmRun Q x q).2 = x}.toFinset : Finset (ZMod p)) :
          Set (ZMod p)) := by simp
    rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
    simp only [Finset.coe_sort_coe, Fintype.card_coe, ZMod.card]
    gcongr
    rw [← Set.ncard_coe_finset, ← hs]
    exact_mod_cast hn

theorem prob_dlog_success_le_locked : paper_claim_shoupd :=
  (intended_correspondence_shoupd).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_dlog_success_le

/-- Repository statement of `prob_dlog_success_le_sq`. -/
def formal_claim_shoupdsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Shoup.GenericAlg p) (q : ℕ),
    ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | Shoup.output A x q = x}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p)

theorem intended_correspondence_shoupdsq : formal_claim_shoupdsq ↔ paper_claim_shoupdsq := by
  unfold formal_claim_shoupdsq paper_claim_shoupdsq
  constructor
  · intro h p _ Q G q
    have := h p ⟨Q, G⟩ q
    rwa [shoup_uniform_toReal, shoup_success_set_eq] at this
  · intro h p _ A q
    obtain ⟨Q, G⟩ := A
    rw [shoup_uniform_toReal, shoup_success_set_eq]
    exact h p Q G q

theorem prob_dlog_success_le_sq_locked : paper_claim_shoupdsq :=
  (intended_correspondence_shoupdsq).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_dlog_success_le_sq

end Shoup

section ShoupPMF

open EllipticCurve_y2_x3_x2_12.A2Follow EllipticCurve_y2_x3_x2_12.A2Follow.Shoup

/-- Bridge: the repository's real table is the paper's. -/
theorem shoup_rgReal_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M) (x : ZMod p)
    (ms : List M) : Shoup.realTab A x ms = Paper.rgReal A.query x ms := by
  induction ms with
  | nil => simp [Shoup.realTab, Shoup.tab, Shoup.push, Shoup.answer, Paper.rgReal]
  | cons m ms ih =>
    simp only [Shoup.realTab] at ih ⊢
    simp only [Shoup.tab, Shoup.push, Shoup.answer, Paper.rgReal, ih]

/-- Bridge: the repository's simulated table is the paper's. -/
theorem shoup_rgSim_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M) (ms : List M) :
    Shoup.simTab A ms = Paper.rgSim A.query ms := by
  induction ms with
  | nil => simp [Shoup.simTab, Shoup.tab, Shoup.push, Shoup.answer, Paper.rgSim]
  | cons m ms ih =>
    simp only [Shoup.simTab] at ih ⊢
    simp only [Shoup.tab, Shoup.push, Shoup.answer, Paper.rgSim, ih]

theorem shoup_play_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M)
    (view : List M → List (List Bool)) (k : ℕ) :
    Shoup.play A view k = Paper.rgPlay (p := p) A.step view k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Shoup.play, Paper.rgPlay, ih]

/-- Bridge: the repository's real game is the paper's. -/
theorem shoup_realGame_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M)
    (q : ℕ) : Shoup.realGame A q = Paper.realG A.step A.query A.guess q := by
  simp only [Shoup.realGame, Shoup.outcome, Paper.realG, shoup_play_eq, shoup_rgReal_eq,
    PMF.bind_bind, PMF.pure_bind]

/-- Bridge: the repository's ideal game is the paper's. -/
theorem shoup_idealGame_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M)
    (q : ℕ) : Shoup.idealGame A q = Paper.idealG A.step A.query A.guess q := by
  simp only [Shoup.idealGame, Shoup.withSecret, Shoup.outcome, Paper.idealG, shoup_play_eq,
    shoup_rgSim_eq, PMF.bind_bind, PMF.pure_bind]

theorem shoup_bad_eq (p : ℕ) [Fact p.Prime] {M : Type} (A : Shoup.RandGenericAlg p M) :
    Shoup.Bad A = {z : (List M × ZMod p) × ZMod p | ∃ u ∈ (Paper.rgSim A.query z.1.1).1,
      ∃ w ∈ (Paper.rgSim A.query z.1.1).1, u ≠ w ∧ u.1 * z.2 + u.2 = w.1 * z.2 + w.2} := by
  ext z
  simp only [Shoup.Bad, Set.mem_setOf_eq, shoup_rgSim_eq, Shoup.ev]

theorem shoup_pmf_set_eq (p : ℕ) [Fact p.Prime] :
    {z : Finset (ZMod p × ZMod p) × ZMod p | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧
      Shoup.ev z.2 u = Shoup.ev z.2 w} =
    {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ u.1 * z.2 + u.2 = w.1 * z.2 + w.2} := by
  ext z
  simp only [Set.mem_setOf_eq, Shoup.ev]

theorem shoup_withSecret_eq (p : ℕ) [Fact p.Prime] (μ : PMF (Finset (ZMod p × ZMod p))) :
    (Shoup.withSecret μ : PMF (Finset (ZMod p × ZMod p) × ZMod p)) =
      μ.bind fun T => (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure (T, x) := by
  simp only [Shoup.withSecret]

/-- Repository statement of `prob_collision_pmf_le`. -/
def formal_claim_shouppmf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ),
    (∀ T ∈ μ.support, T.card ≤ q + 2) →
    ((Shoup.withSecret μ).toOuterMeasure
      {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ Shoup.ev z.2 u = Shoup.ev z.2 w}).toReal ≤
      ((q + 2).choose 2 : ℝ) / p

theorem intended_correspondence_shouppmf : formal_claim_shouppmf ↔ paper_claim_shouppmf := by
  unfold formal_claim_shouppmf paper_claim_shouppmf
  constructor
  · intro h p _ μ q hμ
    have := h p μ q hμ
    rwa [shoup_pmf_set_eq, shoup_withSecret_eq] at this
  · intro h p _ μ q hμ
    rw [shoup_pmf_set_eq, shoup_withSecret_eq]
    exact h p μ q hμ

theorem prob_collision_pmf_le_locked : paper_claim_shouppmf :=
  (intended_correspondence_shouppmf).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_collision_pmf_le

/-- Repository statement of `prob_collision_pmf_le_sq`. -/
def formal_claim_shouppmfsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ),
    (∀ T ∈ μ.support, T.card ≤ q + 2) →
    ((Shoup.withSecret μ).toOuterMeasure
      {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ Shoup.ev z.2 u = Shoup.ev z.2 w}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p)

theorem intended_correspondence_shouppmfsq : formal_claim_shouppmfsq ↔ paper_claim_shouppmfsq := by
  unfold formal_claim_shouppmfsq paper_claim_shouppmfsq
  constructor
  · intro h p _ μ q hμ
    have := h p μ q hμ
    rwa [shoup_pmf_set_eq, shoup_withSecret_eq] at this
  · intro h p _ μ q hμ
    rw [shoup_pmf_set_eq, shoup_withSecret_eq]
    exact h p μ q hμ

theorem prob_collision_pmf_le_sq_locked : paper_claim_shouppmfsq :=
  (intended_correspondence_shouppmfsq).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_collision_pmf_le_sq

/-- Repository statement of `real_ideal_dist_le_bad`. -/
def formal_claim_shoupdist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (A : Shoup.RandGenericAlg p M) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)),
    |((Shoup.realGame A q).toOuterMeasure E).toReal -
        ((Shoup.idealGame A q).toOuterMeasure E).toReal| ≤
      ((Shoup.idealGame A q).toOuterMeasure (Shoup.Bad A)).toReal

theorem intended_correspondence_shoupdist : formal_claim_shoupdist ↔ paper_claim_shoupdist := by
  unfold formal_claim_shoupdist paper_claim_shoupdist
  constructor
  · intro h p _ M St Qm Gs q E
    have := h p M ⟨St, Qm, Gs⟩ q E
    rwa [shoup_realGame_eq, shoup_idealGame_eq, shoup_bad_eq] at this
  · intro h p _ M A q E
    rw [shoup_realGame_eq, shoup_idealGame_eq, shoup_bad_eq]
    exact h p M A.step A.query A.guess q E

theorem real_ideal_dist_le_bad_locked : paper_claim_shoupdist :=
  (intended_correspondence_shoupdist).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.real_ideal_dist_le_bad

/-- Repository statement of `real_ideal_advantage_le`. -/
def formal_claim_shoupadv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (A : Shoup.RandGenericAlg p M) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)),
    |((Shoup.realGame A q).toOuterMeasure E).toReal -
        ((Shoup.idealGame A q).toOuterMeasure E).toReal| ≤ ((q : ℝ) + 2) ^ 2 / (2 * p)

theorem intended_correspondence_shoupadv : formal_claim_shoupadv ↔ paper_claim_shoupadv := by
  unfold formal_claim_shoupadv paper_claim_shoupadv
  constructor
  · intro h p _ M St Qm Gs q E
    have := h p M ⟨St, Qm, Gs⟩ q E
    rwa [shoup_realGame_eq, shoup_idealGame_eq] at this
  · intro h p _ M A q E
    rw [shoup_realGame_eq, shoup_idealGame_eq]
    exact h p M A.step A.query A.guess q E

theorem real_ideal_advantage_le_locked : paper_claim_shoupadv :=
  (intended_correspondence_shoupadv).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.real_ideal_advantage_le

/-- Repository statement of `prob_rand_dlog_success_le_sq`. -/
def formal_claim_shouprsq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (A : Shoup.RandGenericAlg p M) (q : ℕ),
    ((Shoup.realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal ≤ ((q : ℝ) + 2) ^ 2 / (2 * p)

theorem intended_correspondence_shouprsq : formal_claim_shouprsq ↔ paper_claim_shouprsq := by
  unfold formal_claim_shouprsq paper_claim_shouprsq
  constructor
  · intro h p _ M St Qm Gs q
    have := h p M ⟨St, Qm, Gs⟩ q
    rwa [shoup_realGame_eq] at this
  · intro h p _ M A q
    rw [shoup_realGame_eq]
    exact h p M A.step A.query A.guess q

theorem prob_rand_dlog_success_le_sq_locked : paper_claim_shouprsq :=
  (intended_correspondence_shouprsq).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.prob_rand_dlog_success_le_sq

/-- Repository statement of `sqrt_le_of_rand_dlog_success_ge`. -/
def formal_claim_shoupsqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (A : Shoup.RandGenericAlg p M) (q : ℕ) (ε : ℝ),
    ε ≤ ((Shoup.realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal →
    Real.sqrt (2 * p * ε) ≤ (q : ℝ) + 2

theorem intended_correspondence_shoupsqrt : formal_claim_shoupsqrt ↔ paper_claim_shoupsqrt := by
  unfold formal_claim_shoupsqrt paper_claim_shoupsqrt
  constructor
  · intro h p _ M St Qm Gs q ε _ hε
    exact h p M ⟨St, Qm, Gs⟩ q ε (by rwa [shoup_realGame_eq])
  · intro h p _ M A q ε hε
    by_cases h0 : 0 ≤ ε
    · exact h p M A.step A.query A.guess q ε h0 (by rwa [← shoup_realGame_eq])
    · rw [Real.sqrt_eq_zero_of_nonpos]
      · positivity
      · have : ε ≤ 0 := le_of_not_ge h0
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith

theorem sqrt_le_of_rand_dlog_success_ge_locked : paper_claim_shoupsqrt :=
  (intended_correspondence_shoupsqrt).mp @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.sqrt_le_of_rand_dlog_success_ge


end ShoupPMF

/-- Repository statement of `minDescHard_blindAdv`. -/
def formal_claim_blindhard : Prop :=
  ∀ F : GenFamily, SuperPoly F → MinDescHard (blindAdv F) ∧ OneWay (blindAdv F)

theorem intended_correspondence_blindhard : formal_claim_blindhard ↔ paper_claim_blindhard := by
  unfold formal_claim_blindhard paper_claim_blindhard
  constructor
  · intro h G inst P hP hS
    let F : GenFamily := { G := G, grp := inst, P := P, finOrd := hP }
    obtain ⟨h1, h2⟩ := h F hS
    refine ⟨fun B hB => ?_, fun A hA => ?_⟩
    · have e : Paper.descG G P B = descSucc F B :=
        funext fun n => (congrFun (descSucc_eq_ncard' (F := F) B) n).symm
      rw [e]
      exact (negl_iff _).2 (h1 B hB)
    · have e : Paper.invG G P A = invSucc F A :=
        funext fun n => (congrFun (invSucc_eq_ncard' (F := F) A) n).symm
      rw [e]
      exact (negl_iff _).2 (h2 A hA)
  · intro h F hF
    obtain ⟨h1, h2⟩ := h F.G F.P F.finOrd hF
    refine ⟨fun B hB => ?_, fun A hA => ?_⟩
    · have e : Paper.descG F.G F.P B = descSucc F B :=
        funext fun n => (congrFun (descSucc_eq_ncard' (F := F) B) n).symm
      have := h1 B hB
      rw [e] at this
      exact (negl_iff _).1 this
    · have e : Paper.invG F.G F.P A = invSucc F A :=
        funext fun n => (congrFun (invSucc_eq_ncard' (F := F) A) n).symm
      have := h2 A hA
      rw [e] at this
      exact (negl_iff _).1 this

theorem minDescHard_blindAdv_locked : paper_claim_blindhard :=
  (intended_correspondence_blindhard).mp @EllipticCurve_y2_x3_x2_12.LiuPass.minDescHard_blindAdv

/-- Repository statement of `superPoly_cyclicFamily`. -/
def formal_claim_cyclic : Prop :=
  SuperPoly cyclicFamily

theorem intended_correspondence_cyclic : formal_claim_cyclic ↔ paper_claim_cyclic := by
  unfold formal_claim_cyclic paper_claim_cyclic
  constructor
  · intro h c
    obtain ⟨N, hN⟩ := h c
    exact ⟨N, fun n hn => by
      have := hN n hn
      rwa [cyclicFamily_ord, ← ZMod.addOrderOf_one ((n + 1) ^ n)] at this⟩
  · intro h c
    obtain ⟨N, hN⟩ := h c
    exact ⟨N, fun n hn => by
      have := hN n hn
      rwa [cyclicFamily_ord, ← ZMod.addOrderOf_one ((n + 1) ^ n)]⟩

theorem superPoly_cyclicFamily_locked : paper_claim_cyclic :=
  (intended_correspondence_cyclic).mp EllipticCurve_y2_x3_x2_12.LiuPass.superPoly_cyclicFamily

end

end Entries

end EllipticCurve_y2_x3_x2_12.A2Semantics
