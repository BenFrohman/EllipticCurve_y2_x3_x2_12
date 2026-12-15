# A Liu–Pass-style bridge for point generation on E : y² = x³ + x² − 12

Copyright (c) 2026 Benjamin Stanley Frohman. This document is licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). The Lean code is released
under the Apache 2.0 license.

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718), Independent Researcher,
Texas, United States.

Status: the bridge, (A1) for concrete classes and the non-vacuity of (A2) are kernel-checked and in the paper (Section 6); (A2) for efficient classes is open. This is not the Liu–Pass theorem, and not a resolution of P vs NP.

## 1. The curve

E : y² = x³ + x² − 12, Weierstrass coefficients [a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, −12].

| Invariant | Value | Source |
|---|---|---|
| Discriminant Δ | −61440 = −2¹²·3·5 | **Kernel-checked** (`E_Δ`); also PARI and LMFDB |
| Good reduction at p ∤ 30 | Δ ≢ 0 mod p | **Kernel-checked** (`E_Δ_ne_zero`) |
| (2, 0) has exact order 2 | in E(ℚ), and in E(𝔽_p) for odd p | **Kernel-checked** (`addOrderOf_T₂`, `addOrderOf_T₂_rat`) |
| E(𝔽_p) finite | every base point has finite order | **Kernel-checked** (`point_finite`, `CurveInstance.finOrd`) |
| Conductor | 240 = 2⁴·3·5 | PARI `ellglobalred`; LMFDB (evidence only) |
| Labels | LMFDB 240.d7, Cremona 240d1 | LMFDB page 240.d7 (evidence only) |
| j-invariant | −1/15 (c₄ = 16, c₆ = 10304) | PARI; LMFDB (evidence only) |
| Rank of E(ℚ) | 0 | PARI `ellrank` bounds [0, 0]; analytic rank 0, L(E,1) ≈ 1.59624; LMFDB (evidence only) |
| E(ℚ)_tors | ℤ/2ℤ = {O, (2,0)} | PARI `elltors`; LMFDB (evidence only) |
| Tamagawa product, Ш_an | 4, 1 | LMFDB (evidence only) |

Python/PARI/LMFDB results are evidence, not proof. The rank and the full torsion subgroup are
**not** kernel-checked in this repository (`Rank.lean` keeps the rank parameterized).

## 2. What Lean proves

Files: `EllipticCurve_y2_x3_x2_12/LiuPass/Framework.lean`, `EllipticCurve_y2_x3_x2_12/LiuPass/Curve.lean`.

**Setting.** A generation family gives, for each security parameter n, an additive group Gₙ
and a point Pₙ of finite order ordₙ. The point generator is genₙ(k) = k·Pₙ with k uniform on
{0, …, ordₙ − 1}. The *generation complexity* of a point Q is

  minDescₙ(Q) = min { k : k·Pₙ = Q },

the length-free analogue of a Kolmogorov description of Q relative to the fixed decoder
k ↦ k·Pₙ. An adversary is any family of maps Aₙ : Gₙ → ℕ. Success probabilities are exact
rationals (counts over the uniform sample space):

  invSucc(A)(n) = Pr_k[ A(k·P)·P = k·P ],  descSucc(B)(n) = Pr_k[ B(k·P) = minDesc(k·P) ].

An adversary class C is any predicate on adversaries that is closed under reducing outputs
mod ordₙ. Negligible: ∀c ∃N ∀n ≥ N, ε(n) ≤ 1/(n+1)^c. Mild hardness: ∃c ∃N ∀n ≥ N,
ε(n) ≤ 1 − 1/(n+1)^c.

**Main theorem** (`liuPass_style_equivalence`). For every sequence of primes pₙ ∤ 30 with base
points Pₙ ∈ E(𝔽_{pₙ}), and every adversary class C closed under reduction mod ord Pₙ:

  OneWay C ↔ MinDescHard C,

that is, (∀A ∈ C, invSucc(A) negligible) ↔ (∀B ∈ C, descSucc(B) negligible).

**Conditional bridge** (`oneWay_of_minDescHard`): the only hypothesis besides the data
(I, C) is `hHard : MinDescHard C`, and the conclusion is `OneWay C`.

**Mild version** (`liuPass_style_equivalence_mild`): WeakOneWay C ↔ MinDescMildlyHard C.

**Engine** (`hard_iff`): the equivalence holds for every downward-closed hardness notion. It
rests on two kernel-checked facts: for k < ordₙ, a·P = k·P ↔ a mod ordₙ = k (`gen_eq_gen_iff`),
hence minDesc(k·P) = k (`minDesc_gen`); so invSucc(A) = descSucc(A mod ord) and
descSucc(B) ≤ invSucc(B).

**Non-vacuity** (`not_oneWay_allAdv`, `not_minDescHard_allAdv`, `not_oneWay_allAdv_curve`):
for the class of all adversaries, neither side holds. The exact discrete-log adversary has
success 1. So the hypothesis is a real restriction on C, not a tautology, and OneWay is not
defined as MinDescHard.

Hypotheses of the main results: the data `I : ℕ → CurveInstance` (prime, primality, p ∤ 30, base
point), the adversary class `C` with its closure field `closed_reduce`, and, for the conditional
bridge, `hHard : MinDescHard C`. Axioms (CI run 46607189167, commit 2100c18, `lake env lean AxiomAudit.lean`):

```
'EllipticCurve_y2_x3_x2_12.LiuPass.liuPass_style_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllipticCurve_y2_x3_x2_12.LiuPass.oneWay_of_minDescHard' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllipticCurve_y2_x3_x2_12.LiuPass.liuPass_style_equivalence_mild' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllipticCurve_y2_x3_x2_12.LiuPass.hard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllipticCurve_y2_x3_x2_12.LiuPass.E_Δ' depends on axioms: [propext, Quot.sound]
```

All 19 audited declarations use only standard axioms (full list: CI artifact `axioms.txt`).
CI fails on any other axiom, any `declaration uses 'sorry'` in the full build log, and any
`sorry`/`admit`/`native_decide`/`axiom` in the sources.

## 3. Math and meta-analysis

The equivalence is a **formal bridge** between the average-case meta-complexity of point
generation on a fixed rank-0 curve, namely computing the minimal generation index of a
sampled point, and a concrete candidate one-way function, k ↦ k·P on E(𝔽_p). It is **not a
resolution of P vs NP**. It proves neither that one-way functions exist nor that any problem
is hard. It shows that two hardness assumptions about the same object are interchangeable
against any adversary class with the stated closure property.

What separates it from Liu–Pass (FOCS 2020, "On One-way Functions and Kolmogorov Complexity"):

1. **No universal machine.** Liu–Pass use Kᵗ, time-bounded Kolmogorov complexity relative
   to a universal Turing machine. Here the decoder is the fixed map k ↦ k·P. Their hard
   direction (mild Kᵗ hardness ⇒ OWF, through universal extrapolation and the
   Impagliazzo–Levin / HILL machinery) is the deep part. It has no counterpart here.
2. **No time bounds.** "Efficient" is an abstract class C. Mathlib has no
   probabilistic-polynomial-time framework. Closure under "mod ordₙ" is assumed, not derived.
   In reality it needs ordₙ to be computable in polynomial time, as it is by Schoof's
   algorithm.
3. **Search, not value.** minDesc is the search version, which outputs the description. The
   value version (Kᵗ as a number) is not treated.
4. **Hardness levels match.** Liu–Pass go from *mild* hardness to *strong* OWFs, using
   hardness amplification. Here mild ↔ weak and negligible ↔ strong. Yao amplification is
   not formalized.
5. **Rank 0 is not used.** E(ℚ) = {O, (2,0)} is finite (evidence above). Point generation over ℚ
   is trivial, so all the cryptographic content sits in the reductions E(𝔽_p). The rank-0
   property of E plays no role in any proof, and the theorem holds verbatim for any curve and
   any finite-order base point.
6. **The concrete instance is only a witness.** `instanceSeven` uses p = 7, P = (2,0) of order
   2. It shows the structure is inhabited and implies nothing cryptographic. A meaningful
   instance needs Pₙ of large prime order, which is not formalized.

## 4. Truth Gate status

No `Semantics.lean` lock is created. The English `paper_claim` must be an independent transcription of the paper's statement
before a lock is written. Proposed quote for the transcription: "For every sequence of good primes pₙ
and base points Pₙ ∈ E(𝔽_{pₙ}), and every adversary class closed under reduction mod ord Pₙ,
the generator k ↦ k·Pₙ is one-way against the class if and only if the minimal generation
index is hard on average (negligible success) for the class."

## 5. Rebuild

```bash
lake exe cache get && lake build && lake env lean AxiomAudit.lean
```
Toolchain: leanprover/lean4:v4.22.0, Mathlib v4.22.0 (rev 79e94a0).
