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

/-!
# Truth Gate lock for the (A2) paper (see `A2_TRUTH_GATE.md`)

For every theorem that `paper/a2-formalization.tex` states as Lean-checked (ten entries) there is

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

end

end Paper

/--
@paper: paper/a2-formalization.tex
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
@section: The audit theorems
@quote: "For every $I$, the constant adversary $(n,Q)\mapsto0$ belongs to $\mathrm{polyClass}(I)$."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
-/
def paper_claim_zeromem : Prop :=
  ∀ F : ℕ → Paper.Inst, Paper.InCls F (fun _ _ => 0)

/--
@paper: paper/a2-formalization.tex
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
@section: The audit theorems
@quote: "For every $I$, $\mathrm{polyClass}(I)$ is non-empty."
@quote: "\lean{polyClass}$\,I$ is the least class that contains the polynomial-time adversaries and is closed under reducing outputs modulo $\ord_n$ (assumption (A1)): $B$ is a member iff $B=A$ or $B=\red A$ for some polynomial-time $A$."
@quote: "$A$ is a \emph{polynomial-time adversary} for $I$, written \lean{PolyTimeAdv}$\,I\,A$, if there is a single $f\colon\mathsf{List\,Bool}\to\mathsf{List\,Bool}$ computed by one polynomial-time \mlean{FinTM2}, uniformly in $n$, such that $A_n(Q)=\mathrm{decodeNat}\bigl(f(\mathrm{advInput}\;I\;n\;Q)\bigr)$ for all $n,Q$. The output bit string is read as a natural number by Mathlib's \mlean{decodeNat}, which satisfies $\mathrm{decodeNat}(\mathrm{encodeNat}(m))=m$ (\mlean{decode_encodeNat}), so every natural number is representable."
-/
def paper_claim_nonempty : Prop :=
  ∀ F : ℕ → Paper.Inst, ∃ B, Paper.InCls F B

/--
@paper: paper/a2-formalization.tex
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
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
@sha256: ce22a91f6d722ab557110ecb61adbdfdeffb0e2458d023bc34e194094e8caa61
@section: The audit theorems
@quote: "For the constant family $I_n=(p,P)=(7,(2,0))$, $\neg\,\mathsf{A2}_I$."
@quote: "For a family $I\colon\mathbb{N}\to\mathsf{CurveInstance}$: \emph{every $B\in\mathrm{polyClass}(I)$ has negligible description success}, $\mathsf{A2}_I:=\mathsf{MinDescHard}(\mathrm{polyClass}(I))$, i.e.\ $\forall B\in\mathrm{polyClass}(I)$, $\forall c$, $\exists N$, $\forall n\ge N$, $\descS(B)(n)\le (n+1)^{-c}$."
@quote: "$\ord_n:=\operatorname{addOrderOf}(P_n)$, $\gen_n(k):=k\cdot P_n$ and $\minDesc_n(Q):=\min\{k\in\mathbb{N}:kP_n=Q\}$ (and $0$ if there is no such $k$)."
-/
def paper_claim_seven : Prop :=
  ∃ h : (Paper.Ecv (ZMod 7)).toAffine.Nonsingular 2 0,
    ¬ Paper.A2I (fun _ => (⟨7, by norm_num, by decide, WeierstrassCurve.Affine.Point.some h⟩ : Paper.Inst))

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


end

end Entries

end EllipticCurve_y2_x3_x2_12.A2Semantics
