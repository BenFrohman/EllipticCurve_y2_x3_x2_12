/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.Basic
import EllipticCurve_y2_x3_x2_12.Rank
import EllipticCurve_y2_x3_x2_12.Torsion
import EllipticCurve_y2_x3_x2_12.LiuPass.Assumptions

/-!
# Truth Gate: semantics lock (see `TRUTH_GATE.md`)

PAPER_PATH: paper/elliptic_curve_y2_x3_x2_12.tex
PAPER_SECTION: Whole paper. Every result the paper claims (its "Scope of claims" paragraph): Theorems thm:disc, thm:counts, thm:twotorsion, thm:half, thm:tors, thm:translate, thm:local, thm:rank, thm:liupass, Propositions prop:nonvacuous, prop:A1, prop:A2
PAPER_SHA256: a95cb8155a3ad422e71913eded593ead3d6ac0e227ccac63c7e4e8a2d7a0a876

Locked paper text, quoted verbatim (the scope paragraph, the definitions the bridge uses, and the
statement of every claimed result):

PAPER_QUOTE_BEGIN
\paragraph{Scope of claims.} The results this paper claims are exactly Theorems~\ref{thm:disc}, \ref{thm:counts}, \ref{thm:twotorsion}, \ref{thm:half}, \ref{thm:tors}, \ref{thm:translate}, \ref{thm:local}, \ref{thm:rank} and~\ref{thm:liupass}, and Propositions~\ref{prop:nonvacuous}, \ref{prop:A1} and~\ref{prop:A2}. The remarks record standard facts that are not formalized and are not claimed as formal results.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\paragraph{Setting.} A \emph{generation family} is a sequence of abelian groups $G_n$ with points $P_n\in G_n$ of finite order $N_n=\operatorname{ord}(P_n)$. On the curve, $G_n=E(\mathbb{F}_{p_n})$ for primes $p_n\nmid 30$ (so the model is nonsingular modulo $p_n$ by Theorem~\ref{thm:disc}). The point generator is $\mathrm{gen}_n(k)=kP_n$ with $k$ uniform on $\{0,\dots,N_n-1\}$. The \emph{generation complexity} of a point $Q$ is $\mathrm{minDesc}_n(Q)$, the least $m$ with $mP_n=Q$: a minimal description of $Q$ relative to the fixed decoder $m\mapsto mP_n$, not relative to a universal machine. An adversary is any family of maps $A_n\colon G_n\to\mathbb{N}$. Its inversion success $\mathrm{inv}_A(n)$ is the number of $k<N_n$ with $A_n(kP_n)P_n=kP_n$, divided by $N_n$; its description success $\mathrm{desc}_A(n)$ is the number of $k<N_n$ with $A_n(kP_n)=\mathrm{minDesc}_n(kP_n)$, divided by $N_n$. A sequence $\varepsilon$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N_0$ with $\varepsilon(n)\le(n+1)^{-c}$ for all $n\ge N_0$; it is \emph{mildly hard} if for some $c$ there is $N_0$ with $\varepsilon(n)\le1-(n+1)^{-c}$ for all $n\ge N_0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\paragraph{The two named assumptions.} Let $\mathcal C$ be a class of adversaries.
\begin{itemize}
\item[(A1)] \emph{Closure under reduction.} If $A\in\mathcal C$, then the adversary $Q\mapsto A_n(Q)\bmod N_n$ is in $\mathcal C$.
\item[(A2)] \emph{Average-case hardness of generation complexity.} Every $B\in\mathcal C$ has negligible description success $\mathrm{desc}_B$.
\end{itemize}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:disc}
(a) $\Delta(E) = -61440$, and $61440 = 2^{12}\cdot 3\cdot 5$.
(b) For every prime $p$, the reduction of this model modulo $p$ is singular, that is $\Delta(E)\equiv0\pmod p$, if and only if $p\in\{2,3,5\}$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:counts}
$\#E(\mathbb{F}_7) = 8$ and $\#E(\mathbb{F}_{13}) = 16$, where the number of affine solutions is counted by exhaustive enumeration of all $49$, respectively $169$, pairs $(x,y)$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:twotorsion}
(a) $T$ is a nonsingular point of $E(\mathbb{Q})$ and $2T = O$.
(b) The only rational root of $x^3 + x^2 - 12$ is $x = 2$.
(c) Every $P\in E(\mathbb{Q})$ with $2P = O$ is $O$ or $T$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:half}
No $P\in E(\mathbb{Q})$ satisfies $2P = T$. Consequently every $Q\in E(\mathbb{Q})$ with $4Q = O$ satisfies $2Q = O$: $E(\mathbb{Q})$ has no point of order $4$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:tors}
Let $H$ be a finite abelian group with $\#H = 8$ and let $\mathrm{red}\colon E(\mathbb{Q})_{\mathrm{tors}}\to H$ be an injective group homomorphism. Then every $P\in E(\mathbb{Q})_{\mathrm{tors}}$ is $O$ or $T$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:translate}
For all $x,y$ in any commutative ring, $y^2=x^3+x^2-12$ if and only if $y^2=X(X^2+7X+16)$ with $X=x-2$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:local}
(a) $N^2=-M^4+7M^2e^2-16e^4$ has no solution in $\mathbb{Z}/64\mathbb{Z}$ with $M$ or $e$ odd.
(b) $N^2=-2M^4+7M^2e^2-8e^4$ has no solution in $\mathbb{Z}/32\mathbb{Z}$ with $M$ or $e$ odd.
(c) $N^2=2M^4+7M^2e^2+8e^4$ has no solution in $\mathbb{Z}/3\mathbb{Z}$ with $(M,e)\neq(0,0)$.
(d) $N^2=3M^4-14M^2e^2-5e^4$ has no solution in $\mathbb{Z}/64\mathbb{Z}$ with $M$ or $e$ odd.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}\label{thm:rank}
Let $r,s,s',t,t'$ be natural numbers (to be read as the rank of $E(\mathbb{Q})$, the orders of the two Selmer groups and of the two Tate--Shafarevich groups of the descent) with $2^r\cdot4\cdot t\cdot t' = s\cdot s'$, $s = 1$, $s' = 4$, $t\geq1$ and $t'\geq1$. Then $r = 0$, $t = 1$ and $t' = 1$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}[Liu--Pass-style bridge]\label{thm:liupass}
Let $p_n$ be primes with $p_n\nmid 30$, let $P_n\in E(\mathbb{F}_{p_n})$, and let $\mathcal C$ be any class of adversaries satisfying (A1). Then:
(a) every $A\in\mathcal C$ has negligible $\mathrm{inv}_A$ (the generator is one-way against $\mathcal C$) if and only if (A2) holds;
(b) every $A\in\mathcal C$ has mildly hard $\mathrm{inv}_A$ if and only if every $B\in\mathcal C$ has mildly hard $\mathrm{desc}_B$;
(c) more generally, for every property $\mathcal H$ of sequences that is closed under passing to pointwise smaller sequences, every $A\in\mathcal C$ has $\mathcal H(\mathrm{inv}_A)$ if and only if every $B\in\mathcal C$ has $\mathcal H(\mathrm{desc}_B)$;
(d) negligibility and mild hardness are both closed under passing to pointwise smaller sequences.
In particular, under (A1) and (A2) the generator is one-way against $\mathcal C$.
\end{theorem}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{proposition}[(A2) fails without an efficiency restriction]\label{prop:nonvacuous}
Let $p_n$ be primes with $p_n\nmid 30$ and $P_n\in E(\mathbb{F}_{p_n})$. If $\mathcal C$ is the class of all adversaries, then the generator is not one-way against $\mathcal C$ and (A2) fails.
\end{proposition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{proposition}[(A1) for concrete classes]\label{prop:A1}
Let $(G_n,P_n)$ be any generation family.
(i) If an adversary is blind, i.e.\ there is $g\colon\mathbb{N}\to\mathbb{N}$ with $A_n(Q)=g(n)$ for all $n$ and $Q$, then so is $Q\mapsto A_n(Q)\bmod N_n$.
(ii) For every bound $b\colon\mathbb{N}\to\mathbb{N}$: if $A_n(Q)\le b(n)$ for all $n$ and $Q$, then $A_n(Q)\bmod N_n\le b(n)$ for all $n$ and $Q$.
So the blind adversaries and, for each $b$, the $b$-bounded adversaries satisfy (A1).
\end{proposition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{proposition}[(A2) is not vacuous]\label{prop:A2}
(i) Let $(G_n,P_n)$ be a generation family whose orders grow super-polynomially: for every $c\in\mathbb{N}$ there is $N_0$ with $(n+1)^c\le N_n$ for all $n\ge N_0$. Then every blind adversary has negligible description success, and every blind adversary has negligible inversion success: the blind class satisfies (A2), and the generator is one-way against it.
(ii) The family $G_n=\mathbb{Z}/(n+1)^n\mathbb{Z}$, $P_n=1$ grows super-polynomially: for every $c$ there is $N_0$ with $(n+1)^c\le\operatorname{ord}(1)$ in $\mathbb{Z}/(n+1)^n\mathbb{Z}$ for all $n\ge N_0$.
\end{proposition}
PAPER_QUOTE_END

## Reading of the paper text (the author's sign-off is on this reading)

* `E` is the Weierstrass curve with `[a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, −12]`, written in
  `paper_claim` as the literal `⟨0, 1, 0, 0, -12⟩` (notation `CURVE[R]` below, which is syntax, not
  a constant). `E(ℚ)` is Mathlib's group `WeierstrassCurve.Affine.Point`, `O` is `0`, `T = (2, 0)`
  is `Point.some h` for a proof `h` that `(2, 0)` is nonsingular, `2P` is `2 • P`, `4Q` is `4 • Q`.
* "the reduction modulo `p` is singular" is `Δ = 0` in `ZMod p`.
* `#E(𝔽_p)` is `1 +` the number of pairs in `ZMod p × ZMod p` solving the equation, as the paper
  defines it.
* `E(ℚ)_tors` is `AddCommGroup.torsion`; a finite abelian group of order 8 is a `Fintype` additive
  commutative group of cardinality 8 (in `Type`).
* "`M` or `e` odd" in `ℤ/2ᵏ` is `u.val % 2 = 1 ∨ v.val % 2 = 1`.
* On the curve, a sequence of primes `pₙ ∤ 30` with points `Pₙ ∈ E(𝔽_{pₙ})`; a class of
  adversaries is a predicate on `∀ n, E(𝔽_{pₙ}) → ℕ`; (A1) is closure under
  `A ↦ (n, Q) ↦ A n Q % addOrderOf (P n)`. `inv_A(n)` and `desc_A(n)` are the `Set.ncard` of the
  stated sets of `k < addOrderOf (P n)`, divided by `addOrderOf (P n)`, in `ℚ`; `minDesc` is
  `sInf {m | m • P n = Q}`. "Negligible" and "mildly hard" are transcribed literally, with
  `(n+1)^{-c}` as `1 / ((n : ℚ) + 1) ^ c`.
* A generation family is `G : ℕ → Type` with `AddCommGroup (G n)` and `P n : G n` of finite
  additive order.
* Theorem thm:liupass "In particular ..." is the right-to-left direction of (a) and is covered by
  (a). Proposition prop:A2 (i) is stated for blind adversaries of every generation family of
  super-polynomial order.

`formal_claim` is the conjunction, in the order of the paper, of the statements of the
repository's main theorems (see `mains` in `TruthGateAudit.lean`). `intended_correspondence`
proves `formal_claim ↔ paper_claim` by unfolding the curve `E`, repackaging sequences of primes and
points as `CurveInstance`s and adversary classes as `AdvClass`es, rewriting `P + P` as `2 • P`,
`T₂` as `Point.some _`, and the success probabilities from `Finset.filter` counts with
`Nat.find` to `Set.ncard` fractions with `sInf`. It does not use the main theorems.
-/

namespace TruthGate

open EllipticCurve_y2_x3_x2_12 EllipticCurve_y2_x3_x2_12.LiuPass EllipticCurve_y2_x3_x2_12.Torsion
  EllipticCurve_y2_x3_x2_12.Rank

/-- `4 • Q = (Q + Q) + (Q + Q)` in any additive commutative monoid. -/
theorem four_nsmul_eq {G : Type*} [AddCommMonoid G] (Q : G) :
    (4 : ℕ) • Q = (Q + Q) + (Q + Q) := by
  abel

-- The locked notations below bind `∀`/`∃`, which the quotation precheck cannot inspect.
set_option quotPrecheck false

-- TRUTH-GATE LOCK BEGIN
/-- The curve `y² = x³ + x² − 12` written as a literal (syntax only, no repository constant). -/
local notation "CURVE[" R "]" => (WeierstrassCurve.mk 0 1 0 0 (-12) : WeierstrassCurve R)

/-- Negligible, transcribed literally. -/
local notation "NEGL(" ε ")" => ∀ c : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ε n ≤ 1 / ((n : ℚ) + 1) ^ c

/-- Mildly hard, transcribed literally. -/
local notation "MILD(" ε ")" =>
  ∃ c : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ε n ≤ 1 - 1 / ((n : ℚ) + 1) ^ c

/-- Inversion success: the fraction of `k < ord Pₙ` with `A_n(kPₙ)Pₙ = kPₙ`. -/
local notation "INV(" P ", " A ")" => fun n : ℕ =>
  (({k : ℕ | k < addOrderOf (P n) ∧ (A n (k • P n)) • P n = k • P n}.ncard : ℕ) : ℚ) /
    (addOrderOf (P n) : ℚ)

/-- Description success: the fraction of `k < ord Pₙ` with `A_n(kPₙ) = minDesc_n(kPₙ)`. -/
local notation "DESC(" P ", " A ")" => fun n : ℕ =>
  (({k : ℕ | k < addOrderOf (P n) ∧ A n (k • P n) = sInf {m : ℕ | m • P n = k • P n}}.ncard
    : ℕ) : ℚ) / (addOrderOf (P n) : ℚ)

/-- The statements of the main theorems, in the order of the paper. -/
def formal_claim : Prop :=
  -- thm:disc
  ((E ℚ).Δ = -61440 ∧ (61440 : ℤ) = 2 ^ 12 * 3 * 5) ∧
  (∀ (p : ℕ) [Fact p.Prime], (E (ZMod p)).Δ = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5) ∧
  -- thm:counts
  (((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 8) ∧
  (((Finset.univ : Finset (ZMod 13 × ZMod 13)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 16) ∧
  -- thm:twotorsion
  ((E ℚ).toAffine.Nonsingular 2 0 ∧ T₂ ℚ two_ne_zero + T₂ ℚ two_ne_zero = 0) ∧
  (∀ x : ℚ, x ^ 3 + x ^ 2 - 12 = 0 → x = 2) ∧
  (∀ P : (E ℚ).toAffine.Point, P + P = 0 → P = 0 ∨ P = T₂ ℚ two_ne_zero) ∧
  -- thm:half
  (∀ P : (E ℚ).toAffine.Point, P + P ≠ T₂ ℚ two_ne_zero) ∧
  (∀ Q : (E ℚ).toAffine.Point, (Q + Q) + (Q + Q) = 0 → Q + Q = 0) ∧
  -- thm:tors
  (∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = 8 →
    ∀ red : AddCommGroup.torsion (E ℚ).toAffine.Point →+ H, Function.Injective red →
      ∀ P ∈ AddCommGroup.torsion (E ℚ).toAffine.Point, P = 0 ∨ P = T₂ ℚ two_ne_zero) ∧
  -- thm:translate
  (∀ (R : Type) [CommRing R] (x y : R),
    y ^ 2 = x ^ 3 + x ^ 2 - 12 ↔ y ^ 2 = (x - 2) * ((x - 2) ^ 2 + 7 * (x - 2) + 16)) ∧
  -- thm:local
  (∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ -u ^ 4 + 7 * u ^ 2 * v ^ 2 - 16 * v ^ 4) ∧
  (∀ u v w : ZMod 32, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ -2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 - 8 * v ^ 4) ∧
  (∀ u v w : ZMod 3, (u ≠ 0 ∨ v ≠ 0) → w ^ 2 ≠ 2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 + 8 * v ^ 4) ∧
  (∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ 3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4) ∧
  -- thm:rank
  (∀ r selPhi selDualPhi shaPhi shaDualPhi : ℕ,
    2 ^ r * 4 * shaPhi * shaDualPhi = selPhi * selDualPhi → selPhi = 1 → selDualPhi = 4 →
      1 ≤ shaPhi → 1 ≤ shaDualPhi → r = 0 ∧ shaPhi = 1 ∧ shaDualPhi = 1) ∧
  -- thm:liupass (a), (b), (c), (d)
  (∀ (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I)), OneWay C ↔ MinDescHard C) ∧
  (∀ (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I)),
    WeakOneWay C ↔ MinDescMildlyHard C) ∧
  (∀ (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I)) (Hard : (ℕ → ℚ) → Prop),
    DownwardClosed Hard →
      ((∀ A, C.mem A → Hard (invSucc (curveFamily I) A)) ↔
        (∀ B, C.mem B → Hard (descSucc (curveFamily I) B)))) ∧
  DownwardClosed Negligible ∧ DownwardClosed MildlyHard ∧
  -- prop:nonvacuous
  (∀ I : ℕ → CurveInstance,
    ¬ OneWay (allAdv (curveFamily I)) ∧ ¬ MinDescHard (allAdv (curveFamily I))) ∧
  -- prop:A1
  (∀ (F : GenFamily) (A : Adv F), (∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n) →
    ∃ g : ℕ → ℕ, ∀ n Q, A n Q % addOrderOf (F.P n) = g n) ∧
  (∀ (F : GenFamily) (b : ℕ → ℕ) (A : Adv F), (∀ n Q, A n Q ≤ b n) →
    ∀ n Q, A n Q % addOrderOf (F.P n) ≤ b n) ∧
  -- prop:A2
  (∀ F : GenFamily, SuperPoly F → MinDescHard (blindAdv F) ∧ OneWay (blindAdv F)) ∧
  SuperPoly cyclicFamily

/-- The paper's claims, transcribed from the quoted text in Mathlib terms only. -/
def paper_claim : Prop :=
  -- Theorem thm:disc (a), (b)
  ((CURVE[ℚ]).Δ = -61440 ∧ (61440 : ℤ) = 2 ^ 12 * 3 * 5) ∧
  (∀ (p : ℕ) [Fact p.Prime], (CURVE[ZMod p]).Δ = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5) ∧
  -- Theorem thm:counts
  (((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 8) ∧
  (((Finset.univ : Finset (ZMod 13 × ZMod 13)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 16) ∧
  -- Theorem thm:twotorsion (a), (b), (c)
  (∃ h : (CURVE[ℚ]).toAffine.Nonsingular 2 0,
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some h) = 0) ∧
  (∀ x : ℚ, x ^ 3 + x ^ 2 - 12 = 0 → x = 2) ∧
  (∀ P : (CURVE[ℚ]).toAffine.Point, (2 : ℕ) • P = 0 →
    P = 0 ∨ ∃ h : (CURVE[ℚ]).toAffine.Nonsingular 2 0, P = WeierstrassCurve.Affine.Point.some h) ∧
  -- Theorem thm:half
  (∀ P : (CURVE[ℚ]).toAffine.Point, ∀ h : (CURVE[ℚ]).toAffine.Nonsingular 2 0,
    (2 : ℕ) • P ≠ WeierstrassCurve.Affine.Point.some h) ∧
  (∀ Q : (CURVE[ℚ]).toAffine.Point, (4 : ℕ) • Q = 0 → (2 : ℕ) • Q = 0) ∧
  -- Theorem thm:tors
  (∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = 8 →
    ∀ red : AddCommGroup.torsion (CURVE[ℚ]).toAffine.Point →+ H, Function.Injective red →
      ∀ P ∈ AddCommGroup.torsion (CURVE[ℚ]).toAffine.Point,
        P = 0 ∨ ∃ h : (CURVE[ℚ]).toAffine.Nonsingular 2 0, P = WeierstrassCurve.Affine.Point.some h) ∧
  -- Theorem thm:translate
  (∀ (R : Type) [CommRing R] (x y : R),
    y ^ 2 = x ^ 3 + x ^ 2 - 12 ↔ y ^ 2 = (x - 2) * ((x - 2) ^ 2 + 7 * (x - 2) + 16)) ∧
  -- Theorem thm:local (a), (b), (c), (d)
  (∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ -u ^ 4 + 7 * u ^ 2 * v ^ 2 - 16 * v ^ 4) ∧
  (∀ u v w : ZMod 32, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ -2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 - 8 * v ^ 4) ∧
  (∀ u v w : ZMod 3, (u ≠ 0 ∨ v ≠ 0) → w ^ 2 ≠ 2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 + 8 * v ^ 4) ∧
  (∀ u v w : ZMod 64, (u.val % 2 = 1 ∨ v.val % 2 = 1) →
    w ^ 2 ≠ 3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4) ∧
  -- Theorem thm:rank
  (∀ r s s' t t' : ℕ, 2 ^ r * 4 * t * t' = s * s' → s = 1 → s' = 4 → 1 ≤ t → 1 ≤ t' →
    r = 0 ∧ t = 1 ∧ t' = 1) ∧
  -- Theorem thm:liupass (a)
  (∀ (p : ℕ → ℕ) [∀ n, Fact (p n).Prime], (∀ n, ¬ p n ∣ 30) →
    ∀ (P : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point)
      (Cmem : (∀ n, (CURVE[ZMod (p n)]).toAffine.Point → ℕ) → Prop),
      (∀ A, Cmem A → Cmem (fun n Q => A n Q % addOrderOf (P n))) →
        ((∀ A, Cmem A → NEGL(INV(P, A))) ↔ (∀ B, Cmem B → NEGL(DESC(P, B))))) ∧
  -- Theorem thm:liupass (b)
  (∀ (p : ℕ → ℕ) [∀ n, Fact (p n).Prime], (∀ n, ¬ p n ∣ 30) →
    ∀ (P : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point)
      (Cmem : (∀ n, (CURVE[ZMod (p n)]).toAffine.Point → ℕ) → Prop),
      (∀ A, Cmem A → Cmem (fun n Q => A n Q % addOrderOf (P n))) →
        ((∀ A, Cmem A → MILD(INV(P, A))) ↔ (∀ B, Cmem B → MILD(DESC(P, B))))) ∧
  -- Theorem thm:liupass (c)
  (∀ (p : ℕ → ℕ) [∀ n, Fact (p n).Prime], (∀ n, ¬ p n ∣ 30) →
    ∀ (P : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point)
      (Cmem : (∀ n, (CURVE[ZMod (p n)]).toAffine.Point → ℕ) → Prop),
      (∀ A, Cmem A → Cmem (fun n Q => A n Q % addOrderOf (P n))) →
        ∀ Hard : (ℕ → ℚ) → Prop, (∀ δ ε : ℕ → ℚ, (∀ n, δ n ≤ ε n) → Hard ε → Hard δ) →
          ((∀ A, Cmem A → Hard (INV(P, A))) ↔ (∀ B, Cmem B → Hard (DESC(P, B))))) ∧
  -- Theorem thm:liupass (d)
  (∀ δ ε : ℕ → ℚ, (∀ n, δ n ≤ ε n) → NEGL(ε) → NEGL(δ)) ∧
  (∀ δ ε : ℕ → ℚ, (∀ n, δ n ≤ ε n) → MILD(ε) → MILD(δ)) ∧
  -- Proposition prop:nonvacuous
  (∀ (p : ℕ → ℕ) [∀ n, Fact (p n).Prime], (∀ n, ¬ p n ∣ 30) →
    ∀ P : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point,
      ¬ (∀ A : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point → ℕ, NEGL(INV(P, A))) ∧
      ¬ (∀ B : ∀ n, (CURVE[ZMod (p n)]).toAffine.Point → ℕ, NEGL(DESC(P, B)))) ∧
  -- Proposition prop:A1 (i), (ii)
  (∀ (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n), (∀ n, IsOfFinAddOrder (P n)) →
    ∀ A : ∀ n, G n → ℕ, (∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n) →
      ∃ g : ℕ → ℕ, ∀ n Q, A n Q % addOrderOf (P n) = g n) ∧
  (∀ (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n), (∀ n, IsOfFinAddOrder (P n)) →
    ∀ (b : ℕ → ℕ) (A : ∀ n, G n → ℕ), (∀ n Q, A n Q ≤ b n) →
      ∀ n Q, A n Q % addOrderOf (P n) ≤ b n) ∧
  -- Proposition prop:A2 (i)
  (∀ (G : ℕ → Type) [∀ n, AddCommGroup (G n)] (P : ∀ n, G n), (∀ n, IsOfFinAddOrder (P n)) →
    (∀ c : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ((n : ℚ) + 1) ^ c ≤ (addOrderOf (P n) : ℚ)) →
      (∀ B : ∀ n, G n → ℕ, (∃ g : ℕ → ℕ, ∀ n Q, B n Q = g n) → NEGL(DESC(P, B))) ∧
      (∀ A : ∀ n, G n → ℕ, (∃ g : ℕ → ℕ, ∀ n Q, A n Q = g n) → NEGL(INV(P, A)))) ∧
  -- Proposition prop:A2 (ii)
  (∀ c : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ((n : ℚ) + 1) ^ c ≤ (addOrderOf (1 : ZMod ((n + 1) ^ n)) : ℚ))

/-- `formal_claim ↔ paper_claim`, proved at the level of statements (no main theorem is used). -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  refine and_congr ?disc <| and_congr ?bad <| and_congr ?c7 <| and_congr ?c13 <|
    and_congr ?tA <| and_congr ?tB <| and_congr ?tC <| and_congr ?half <| and_congr ?four <|
    and_congr ?tors <| and_congr ?transl <| and_congr ?l1 <| and_congr ?l2 <| and_congr ?l3 <|
    and_congr ?l4 <| and_congr ?rank <| and_congr ?ba <| and_congr ?bb <| and_congr ?bc <|
    and_congr ?dn <| and_congr ?dm <| and_congr ?nv <| and_congr ?a1i <| and_congr ?a1ii <|
    and_congr ?a2i ?a2ii
  case disc => simp only [E]
  case bad => simp only [E]
  case c7 => exact ⟨fun h => h, fun h => h⟩
  case c13 => exact ⟨fun h => h, fun h => h⟩
  case tA =>
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [two_nsmul]; exact h2⟩
    · rintro ⟨h1, h2⟩
      rw [two_nsmul] at h2
      exact ⟨h1, h2⟩
  case tB => exact ⟨fun h => h, fun h => h⟩
  case tC =>
    constructor
    · intro hF P hP
      rw [two_nsmul] at hP
      rcases hF P hP with h | h
      · exact Or.inl h
      · exact Or.inr ⟨nonsingular_two_zero two_ne_zero, h⟩
    · intro hP P hP2
      rcases hP P (by rw [two_nsmul]; exact hP2) with h | ⟨h, e⟩
      · exact Or.inl h
      · exact Or.inr e
  case half =>
    constructor
    · intro hF P h e
      rw [two_nsmul] at e
      exact hF P e
    · intro hP P e
      exact hP P (nonsingular_two_zero two_ne_zero) (by rw [two_nsmul]; exact e)
  case four =>
    constructor
    · intro hF Q h4
      rw [four_nsmul_eq] at h4
      rw [two_nsmul]
      exact hF Q h4
    · intro hP Q h
      rw [← two_nsmul]
      exact hP Q (by rw [four_nsmul_eq]; exact h)
  case tors =>
    constructor
    · intro hF H _ _ hH red hred P hP
      rcases hF H hH red hred P hP with h | h
      · exact Or.inl h
      · exact Or.inr ⟨nonsingular_two_zero two_ne_zero, h⟩
    · intro hP H _ _ hH red hred P hPm
      rcases hP H hH red hred P hPm with h | ⟨h, e⟩
      · exact Or.inl h
      · exact Or.inr e
  case transl => exact ⟨fun h => h, fun h => h⟩
  case l1 => exact ⟨fun h => h, fun h => h⟩
  case l2 => exact ⟨fun h => h, fun h => h⟩
  case l3 => exact ⟨fun h => h, fun h => h⟩
  case l4 => exact ⟨fun h => h, fun h => h⟩
  case rank => exact ⟨fun h => h, fun h => h⟩
  case ba =>
    constructor
    · intro hF p hp hgood P Cmem hA1
      have := hF (fun n => @CurveInstance.mk (p n) (hp n) (hgood n) (P n)) ⟨Cmem, hA1⟩
      simp only [OneWay, MinDescHard, Negligible, invSucc_eq_ncard, descSucc_eq_ncard] at this
      exact this
    · intro hP I C
      have := @hP (fun n => (I n).p) (fun n => (I n).hp) (fun n => (I n).good) (fun n => (I n).P)
        C.mem C.closed_reduce
      simp only [OneWay, MinDescHard, Negligible, invSucc_eq_ncard, descSucc_eq_ncard]
      exact this
  case bb =>
    constructor
    · intro hF p hp hgood P Cmem hA1
      have := hF (fun n => @CurveInstance.mk (p n) (hp n) (hgood n) (P n)) ⟨Cmem, hA1⟩
      simp only [WeakOneWay, MinDescMildlyHard, MildlyHard, invSucc_eq_ncard,
        descSucc_eq_ncard] at this
      exact this
    · intro hP I C
      have := @hP (fun n => (I n).p) (fun n => (I n).hp) (fun n => (I n).good) (fun n => (I n).P)
        C.mem C.closed_reduce
      simp only [WeakOneWay, MinDescMildlyHard, MildlyHard, invSucc_eq_ncard, descSucc_eq_ncard]
      exact this
  case bc =>
    constructor
    · intro hF p hp hgood P Cmem hA1 Hard hHard
      have := hF (fun n => @CurveInstance.mk (p n) (hp n) (hgood n) (P n)) ⟨Cmem, hA1⟩ Hard hHard
      simp only [invSucc_eq_ncard, descSucc_eq_ncard] at this
      exact this
    · intro hP I C Hard hHard
      have := @hP (fun n => (I n).p) (fun n => (I n).hp) (fun n => (I n).good) (fun n => (I n).P)
        C.mem C.closed_reduce Hard hHard
      simp only [invSucc_eq_ncard, descSucc_eq_ncard]
      exact this
  case dn => exact ⟨fun h => h, fun h => h⟩
  case dm => exact ⟨fun h => h, fun h => h⟩
  case nv =>
    constructor
    · intro hF p hp hgood P
      obtain ⟨h1, h2⟩ := hF (fun n => @CurveInstance.mk (p n) (hp n) (hgood n) (P n))
      refine ⟨fun h => h1 (fun A _ => ?_), fun h => h2 (fun B _ => ?_)⟩
      · rw [invSucc_eq_ncard]; exact h A
      · rw [descSucc_eq_ncard]; exact h B
    · intro hP I
      obtain ⟨h1, h2⟩ := @hP (fun n => (I n).p) (fun n => (I n).hp) (fun n => (I n).good)
        (fun n => (I n).P)
      refine ⟨fun h => h1 (fun A => ?_), fun h => h2 (fun B => ?_)⟩
      · have := h A trivial
        rw [invSucc_eq_ncard] at this <;> exact this
      · have := h B trivial
        rw [descSucc_eq_ncard] at this <;> exact this
  case a1i =>
    constructor
    · intro hF G inst P hfin A hA
      exact hF (@GenFamily.mk G inst P hfin) A hA
    · intro hP F A hA
      exact @hP F.G F.grp F.P F.finOrd A hA
  case a1ii =>
    constructor
    · intro hF G inst P hfin b A hA
      exact hF (@GenFamily.mk G inst P hfin) b A hA
    · intro hP F b A hA
      exact @hP F.G F.grp F.P F.finOrd b A hA
  case a2i =>
    constructor
    · intro hF G inst P hfin hsp
      obtain ⟨h1, h2⟩ := hF (@GenFamily.mk G inst P hfin) hsp
      refine ⟨fun B hB => ?_, fun A hA => ?_⟩
      · have := h1 B hB
        rw [descSucc_eq_ncard] at this <;> exact this
      · have := h2 A hA
        rw [invSucc_eq_ncard] at this <;> exact this
    · intro hP F hsp
      obtain ⟨h1, h2⟩ := @hP F.G F.grp F.P F.finOrd hsp
      refine ⟨fun B hB => ?_, fun A hA => ?_⟩
      · show Negligible (descSucc F B)
        rw [descSucc_eq_ncard]
        exact h1 B hB
      · show Negligible (invSucc F A)
        rw [invSucc_eq_ncard]
        exact h2 A hA
  case a2ii =>
    constructor
    · intro h c
      obtain ⟨N, hN⟩ := h c
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [cyclicFamily_ord] at this
      rw [ZMod.addOrderOf_one]
      exact this
    · intro h c
      obtain ⟨N, hN⟩ := h c
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [ZMod.addOrderOf_one] at this
      rw [cyclicFamily_ord]
      exact this
-- TRUTH-GATE LOCK END

/-- The main theorems prove `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  ⟨discriminant_eq, singular_reduction_iff, point_count_F7, point_count_F13,
    T2_facts, cubic_rat_root_unique, two_torsion, no_half_T2, no_order_four,
    fun _ _ _ hH red hred => torsion_of_injective_red hH red hred,
    translate_model,
    phi_space_neg1_insoluble_mod64, phi_space_neg2_insoluble_mod32, phi_space_two_insoluble_mod3,
    dual_phi_space_3_insoluble_mod64, rank_eq_zero_of_two_descent,
    liuPass_style_equivalence, liuPass_style_equivalence_mild, liuPass_curve_hard_iff,
    negligible_downwardClosed, mildlyHard_downwardClosed, allAdv_curve_nonvacuous,
    blind_closed_reduce, bounded_closed_reduce, fun _ h => minDescHard_blindAdv h,
    superPoly_cyclicFamily⟩

/-- The paper's claims hold: `formal_claim_holds` transported across the lock. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end TruthGate
