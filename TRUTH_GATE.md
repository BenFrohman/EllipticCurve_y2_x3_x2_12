# TRUTH GATE — read this first

Author: Benjamin Stanley Frohman. This file is the root instruction for every person and every
automated agent that touches this repository. Load it before any other file.

**Only true, honestly kernel-proved theorems pass this gate. Nothing from this repository is
published, released, deposited on Zenodo, cited or claimed unless the `truth-gate` check is green
on the exact commit being cited.** No other green check can stand in for it.

## The issue this gate fixes

A paper states its claims in English. Lean can only prove `formal_claim ↔ paper_claim` once
`paper_claim` is itself written in Lean. If `paper_claim` were simply *defined to be*
`formal_claim` (or an alias of it, or something that unfolds to it), `intended_correspondence`
would be `Iff.rfl`: empty, proving nothing about the paper. A green certificate could then certify
a statement different from the one the paper makes.

## The rule (binding)

1. `paper_claim` is an **independent Lean transcription of every claim of the paper**, written in
   Mathlib terms only (the kernel audit fails if its body uses any constant of this repository),
   with every hypothesis the paper states. The verbatim quotes, the paper path, its sha256 and the
   section are recorded in `EllipticCurve_y2_x3_x2_12/Semantics.lean` **and** below.
2. `paper_claim` never references or aliases `formal_claim`.
3. `intended_correspondence : formal_claim ↔ paper_claim` has a substantive proof, is not
   `Iff.rfl`/`rfl`, and does not use the main theorems (checked by reachability in the kernel
   audit).
4. `formal_claim` is the conjunction of the statements of the main theorems listed below;
   `formal_claim_holds` is built from them and `paper_claim_holds` is its transport across the
   correspondence.
5. Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or
   new `axiom` anywhere in the repository.
6. If the paper's English cannot be faithfully transcribed, or is not what Lean proves, the gate
   stays **red** and the mismatch is reported. Never weaken `paper_claim`, drop a hypothesis, or
   redefine it to match the formal side. The paper changes only to state exactly what the kernel
   proves, and the lock covers **every** theorem and proposition of the paper (whole-paper
   coverage is checked mechanically).
7. Open problems stay hypotheses. Assumption (A2) of the Liu–Pass-style bridge, for any efficient
   adversary class, is open: it says that this specific family `k ↦ k • Pₙ` is one-way against the
   stated adversary class (it is not claimed to be equivalent to the existence of one-way functions in
   general, and that it would imply P ≠ NP is only a sketch, not formalized); it is a hypothesis
   of the bridge, never an axiom. Nothing here claims an open problem solved.
8. The lock region of `Semantics.lean`, the quotes and `TRUTH_GATE.lock` change only with the
   author's explicit sign-off.
9. Commits are authored by Benjamin Stanley Frohman only, with no AI co-author trailers. No
   force-push and no history rewriting.

## The lock

* Paper: `paper/elliptic_curve_y2_x3_x2_12.tex`
* Paper sha256: `585de924290ce6386d6f3668f6d22b58c246d274a7e71de5a5c3dd90e21e33ed`
* Section: Whole paper. Every result the paper claims (its "Scope of claims" paragraph): Theorems thm:disc, thm:counts, thm:twotorsion, thm:half, thm:tors, thm:translate, thm:local, thm:rank, thm:liupass, Propositions prop:nonvacuous, prop:A1, prop:A2
* Lock region sha256 (text between the `TRUTH-GATE LOCK` markers of `Semantics.lean`): `52000088fbf14a0ac91e75329468f17fa1f904ff598c1f5395dcbe8b1933fbc9`
* Toolchain: `leanprover/lean4:v4.22.0`, Mathlib `v4.22.0`

Main theorems (`formal_claim` is the conjunction of their statements):

* `EllipticCurve_y2_x3_x2_12.Torsion.discriminant_eq`
* `EllipticCurve_y2_x3_x2_12.Torsion.singular_reduction_iff`
* `EllipticCurve_y2_x3_x2_12.point_count_F7`
* `EllipticCurve_y2_x3_x2_12.point_count_F13`
* `EllipticCurve_y2_x3_x2_12.Torsion.T2_facts`
* `EllipticCurve_y2_x3_x2_12.Torsion.cubic_rat_root_unique`
* `EllipticCurve_y2_x3_x2_12.Torsion.two_torsion`
* `EllipticCurve_y2_x3_x2_12.Torsion.no_half_T2`
* `EllipticCurve_y2_x3_x2_12.Torsion.no_order_four`
* `EllipticCurve_y2_x3_x2_12.Torsion.torsion_of_injective_red`
* `EllipticCurve_y2_x3_x2_12.Rank.translate_model`
* `EllipticCurve_y2_x3_x2_12.Rank.phi_space_neg1_insoluble_mod64`
* `EllipticCurve_y2_x3_x2_12.Rank.phi_space_neg2_insoluble_mod32`
* `EllipticCurve_y2_x3_x2_12.Rank.phi_space_two_insoluble_mod3`
* `EllipticCurve_y2_x3_x2_12.Rank.dual_phi_space_3_insoluble_mod64`
* `EllipticCurve_y2_x3_x2_12.Rank.rank_eq_zero_of_two_descent`
* `EllipticCurve_y2_x3_x2_12.LiuPass.liuPass_style_equivalence`
* `EllipticCurve_y2_x3_x2_12.LiuPass.liuPass_style_equivalence_mild`
* `EllipticCurve_y2_x3_x2_12.LiuPass.liuPass_curve_hard_iff`
* `EllipticCurve_y2_x3_x2_12.LiuPass.negligible_downwardClosed`
* `EllipticCurve_y2_x3_x2_12.LiuPass.mildlyHard_downwardClosed`
* `EllipticCurve_y2_x3_x2_12.LiuPass.allAdv_curve_nonvacuous`
* `EllipticCurve_y2_x3_x2_12.LiuPass.blind_closed_reduce`
* `EllipticCurve_y2_x3_x2_12.LiuPass.bounded_closed_reduce`
* `EllipticCurve_y2_x3_x2_12.LiuPass.minDescHard_blindAdv`
* `EllipticCurve_y2_x3_x2_12.LiuPass.superPoly_cyclicFamily`

Locked paper text, verbatim:

```latex
\paragraph{Scope of claims.} The results this paper claims are exactly Theorems~\ref{thm:disc}, \ref{thm:counts}, \ref{thm:twotorsion}, \ref{thm:half}, \ref{thm:tors}, \ref{thm:translate}, \ref{thm:local}, \ref{thm:rank} and~\ref{thm:liupass}, and Propositions~\ref{prop:nonvacuous}, \ref{prop:A1} and~\ref{prop:A2}. The remarks record standard facts that are not formalized and are not claimed as formal results.
```

```latex
\paragraph{Setting.} A \emph{generation family} is a sequence of abelian groups $G_n$ with points $P_n\in G_n$ of finite order $N_n=\operatorname{ord}(P_n)$. On the curve, $G_n=E(\mathbb{F}_{p_n})$ for primes $p_n\nmid 30$ (so the model is nonsingular modulo $p_n$ by Theorem~\ref{thm:disc}). The point generator is $\mathrm{gen}_n(k)=kP_n$ with $k$ uniform on $\{0,\dots,N_n-1\}$. The \emph{generation complexity} of a point $Q$ is $\mathrm{minDesc}_n(Q)$, the least $m$ with $mP_n=Q$: a minimal description of $Q$ relative to the fixed decoder $m\mapsto mP_n$, not relative to a universal machine. An adversary is any family of maps $A_n\colon G_n\to\mathbb{N}$. Its inversion success $\mathrm{inv}_A(n)$ is the number of $k<N_n$ with $A_n(kP_n)P_n=kP_n$, divided by $N_n$; its description success $\mathrm{desc}_A(n)$ is the number of $k<N_n$ with $A_n(kP_n)=\mathrm{minDesc}_n(kP_n)$, divided by $N_n$. A sequence $\varepsilon$ is \emph{negligible} if for every $c\in\mathbb{N}$ there is $N_0$ with $\varepsilon(n)\le(n+1)^{-c}$ for all $n\ge N_0$; it is \emph{mildly hard} if for some $c$ there is $N_0$ with $\varepsilon(n)\le1-(n+1)^{-c}$ for all $n\ge N_0$.
```

```latex
\paragraph{The two named assumptions.} Let $\mathcal C$ be a class of adversaries.
\begin{itemize}
\item[(A1)] \emph{Closure under reduction.} If $A\in\mathcal C$, then the adversary $Q\mapsto A_n(Q)\bmod N_n$ is in $\mathcal C$.
\item[(A2)] \emph{Average-case hardness of generation complexity.} Every $B\in\mathcal C$ has negligible description success $\mathrm{desc}_B$.
\end{itemize}
```

```latex
\begin{theorem}\label{thm:disc}
(a) $\Delta(E) = -61440$, and $61440 = 2^{12}\cdot 3\cdot 5$.
(b) For every prime $p$, the reduction of this model modulo $p$ is singular, that is $\Delta(E)\equiv0\pmod p$, if and only if $p\in\{2,3,5\}$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:counts}
$\#E(\mathbb{F}_7) = 8$ and $\#E(\mathbb{F}_{13}) = 16$, where the number of affine solutions is counted by exhaustive enumeration of all $49$, respectively $169$, pairs $(x,y)$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:twotorsion}
(a) $T$ is a nonsingular point of $E(\mathbb{Q})$ and $2T = O$.
(b) The only rational root of $x^3 + x^2 - 12$ is $x = 2$.
(c) Every $P\in E(\mathbb{Q})$ with $2P = O$ is $O$ or $T$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:half}
No $P\in E(\mathbb{Q})$ satisfies $2P = T$. Consequently every $Q\in E(\mathbb{Q})$ with $4Q = O$ satisfies $2Q = O$: $E(\mathbb{Q})$ has no point of order $4$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:tors}
Let $H$ be a finite abelian group with $\#H = 8$ and let $\mathrm{red}\colon E(\mathbb{Q})_{\mathrm{tors}}\to H$ be an injective group homomorphism. Then every $P\in E(\mathbb{Q})_{\mathrm{tors}}$ is $O$ or $T$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:translate}
For all $x,y$ in any commutative ring, $y^2=x^3+x^2-12$ if and only if $y^2=X(X^2+7X+16)$ with $X=x-2$.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:local}
(a) $N^2=-M^4+7M^2e^2-16e^4$ has no solution in $\mathbb{Z}/64\mathbb{Z}$ with $M$ or $e$ odd.
(b) $N^2=-2M^4+7M^2e^2-8e^4$ has no solution in $\mathbb{Z}/32\mathbb{Z}$ with $M$ or $e$ odd.
(c) $N^2=2M^4+7M^2e^2+8e^4$ has no solution in $\mathbb{Z}/3\mathbb{Z}$ with $(M,e)\neq(0,0)$.
(d) $N^2=3M^4-14M^2e^2-5e^4$ has no solution in $\mathbb{Z}/64\mathbb{Z}$ with $M$ or $e$ odd.
\end{theorem}
```

```latex
\begin{theorem}\label{thm:rank}
Let $r,s,s',t,t'$ be natural numbers (to be read as the rank of $E(\mathbb{Q})$, the orders of the two Selmer groups and of the two Tate--Shafarevich groups of the descent) with $2^r\cdot4\cdot t\cdot t' = s\cdot s'$, $s = 1$, $s' = 4$, $t\geq1$ and $t'\geq1$. Then $r = 0$, $t = 1$ and $t' = 1$.
\end{theorem}
```

```latex
\begin{theorem}[Liu--Pass-style bridge]\label{thm:liupass}
Let $p_n$ be primes with $p_n\nmid 30$, let $P_n\in E(\mathbb{F}_{p_n})$, and let $\mathcal C$ be any class of adversaries satisfying (A1). Then:
(a) every $A\in\mathcal C$ has negligible $\mathrm{inv}_A$ (the generator is one-way against $\mathcal C$) if and only if (A2) holds;
(b) every $A\in\mathcal C$ has mildly hard $\mathrm{inv}_A$ if and only if every $B\in\mathcal C$ has mildly hard $\mathrm{desc}_B$;
(c) more generally, for every property $\mathcal H$ of sequences that is closed under passing to pointwise smaller sequences, every $A\in\mathcal C$ has $\mathcal H(\mathrm{inv}_A)$ if and only if every $B\in\mathcal C$ has $\mathcal H(\mathrm{desc}_B)$;
(d) negligibility and mild hardness are both closed under passing to pointwise smaller sequences.
In particular, under (A1) and (A2) the generator is one-way against $\mathcal C$.
\end{theorem}
```

```latex
\begin{proposition}[(A2) fails without an efficiency restriction]\label{prop:nonvacuous}
Let $p_n$ be primes with $p_n\nmid 30$ and $P_n\in E(\mathbb{F}_{p_n})$. If $\mathcal C$ is the class of all adversaries, then the generator is not one-way against $\mathcal C$ and (A2) fails.
\end{proposition}
```

```latex
\begin{proposition}[(A1) for concrete classes]\label{prop:A1}
Let $(G_n,P_n)$ be any generation family.
(i) If an adversary is blind, i.e.\ there is $g\colon\mathbb{N}\to\mathbb{N}$ with $A_n(Q)=g(n)$ for all $n$ and $Q$, then so is $Q\mapsto A_n(Q)\bmod N_n$.
(ii) For every bound $b\colon\mathbb{N}\to\mathbb{N}$: if $A_n(Q)\le b(n)$ for all $n$ and $Q$, then $A_n(Q)\bmod N_n\le b(n)$ for all $n$ and $Q$.
So the blind adversaries and, for each $b$, the $b$-bounded adversaries satisfy (A1).
\end{proposition}
```

```latex
\begin{proposition}[(A2) is not vacuous]\label{prop:A2}
(i) Let $(G_n,P_n)$ be a generation family whose orders grow super-polynomially: for every $c\in\mathbb{N}$ there is $N_0$ with $(n+1)^c\le N_n$ for all $n\ge N_0$. Then every blind adversary has negligible description success, and every blind adversary has negligible inversion success: the blind class satisfies (A2), and the generator is one-way against it.
(ii) The family $G_n=\mathbb{Z}/(n+1)^n\mathbb{Z}$, $P_n=1$ grows super-polynomially: for every $c$ there is $N_0$ with $(n+1)^c\le\operatorname{ord}(1)$ in $\mathbb{Z}/(n+1)^n\mathbb{Z}$ for all $n\ge N_0$.
\end{proposition}
```

## What the gate checks mechanically

`scripts/verify-lock.sh` (workflow `.github/workflows/truth-gate.yml`) runs:

* `scripts/truth_gate_check.py`: paper sha256 against the lock, `Semantics.lean` and this file;
  every quote verbatim in the paper and here; every theorem/proposition environment of the paper
  and its "Scope of claims" paragraph quoted (whole-paper coverage); lock-region hash;
  `paper_claim` does not mention `formal_claim`; the correspondence is not a trivial `rfl`; every
  main theorem listed in the audit; toolchain; forbidden-token scan of every tracked `.lean` file;
* `lake build`, failing on any `sorry` warning or `error:` anywhere in the full log;
* `EllipticCurve_y2_x3_x2_12/TruthGateAudit.lean` (also built as part of the library, so a failing
  audit fails every build): declarations and types present; `collectAxioms` standard-only for the
  lock and every main theorem; `paper_claim` free of repository constants (descending into the auxiliary `_proof_N` terms Lean shares between declarations); the two claims not
  syntactically equal and not definitionally equal; the correspondence reaching no main theorem;
  `formal_claim_holds` using every main theorem; `paper_claim_holds` transported across the
  correspondence;
* a final `TRUTH GATE VERDICT` block (also in the job summary and `truth-gate-report/verdict.txt`).

What it cannot check: whether the transcription is the right reading of the English. That reading
is written out in `Semantics.lean` ("Reading of the paper text") and is the author's sign-off.

## Running the gate locally

```
lake exe cache get
bash scripts/verify-lock.sh
```
