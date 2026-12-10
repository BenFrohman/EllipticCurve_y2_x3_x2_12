/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.Complexity
import EllipticCurve_y2_x3_x2_12.LiuPass.A2

/-!
# The bridge `(A2) ⇒ P ≠ NP`, with the Turing-machine constructions as named hypotheses

## What is asymptotic (A2)

`A2_faithful` (from `LiuPass/A2.lean`) is already a statement about a **family**
`I : ℕ → CurveInstance` of curve instances, indexed by a security parameter, against
polynomial-time `FinTM2` adversaries. It is not a single-group claim. A single fixed
`(p, P)` would make discrete log a constant-size table lookup and would imply nothing about
`P` versus `NP`. This file uses that existing asymptotic definition unchanged.

## What this file proves unconditionally

* `PerfectPolyInverter`: every samplable family admits a polynomial-time adversary with
  inversion success identically `1`.
* `not_A2_of_perfect_poly_inverter`: a perfect poly-time inverter on every samplable family
  refutes `A2_faithful` (because success `1` is not negligible).
* `invSucc_const_one_not_negligible`: the constant-`1` success sequence is not negligible.

## What remains a named hypothesis

* `Hyp_PeqNP_implies_perfect_dlog`: if `P = NP`, then `PerfectPolyInverter`.
  This packages the classical argument (DL verification by double-and-add is in P; the
  bit-by-bit NP-search self-reduction yields a poly-time finder under `P = NP`; the finder
  is realizable as a `FinTM2`). None of those machine constructions is proved in this
  repository or in Mathlib at the pinned revision (composition of poly-time `FinTM2`s is
  itself only a `proof_wanted` there). The hypothesis is an ordinary `Prop`, never an
  `axiom` and never discharged by `sorry`.

## The conditional bridge

* `A2_faithful_implies_PneNP`: under `Hyp_PeqNP_implies_perfect_dlog`,
  `A2_faithful → PneNP`.

## What this file does NOT prove

* It does not prove `A2_faithful`.
* It does not prove `PneNP`.
* It does not prove that the Shoup generic-group bound implies `A2_faithful` (it does not:
  generic algorithms are a subclass of all algorithms).
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open LiuPass
open scoped Classical

/-- Every polynomial-time samplable family admits a polynomial-time adversary that inverts
the point generator on every sample (`invSucc = 1` at every security parameter). -/
def PerfectPolyInverter : Prop :=
  ∀ I : ℕ → CurveInstance, Samplable I →
    ∃ A, PolyTimeAdv I A ∧ ∀ n, invSucc (curveFamily I) A n = 1

/-- The constant-`1` success sequence is not negligible. -/
theorem invSucc_const_one_not_negligible :
    ¬ Negligible (fun _ : ℕ => (1 : ℚ)) :=
  not_negligible_one

/-- **Unconditional.** A perfect polynomial-time inverter on every samplable family refutes
`A2_faithful`. -/
theorem not_A2_of_perfect_poly_inverter (h : PerfectPolyInverter) : ¬ A2_faithful := by
  rintro ⟨I, hS, hA2⟩
  obtain ⟨A, hA, h1⟩ := h I hS
  have hOw : Negligible (invSucc (curveFamily I) A) :=
    (A2_for_iff_oneWay_poly I).1 hA2 A hA
  have hfun : invSucc (curveFamily I) A = fun _ => (1 : ℚ) := funext h1
  rw [hfun] at hOw
  exact not_negligible_one hOw

/-- **Named hypothesis (unproved).** If \(\mathrm{P} = \mathrm{NP}\), then every samplable
family on `E : y² = x³ + x² − 12` admits a perfect polynomial-time discrete-log inverter,
realized as a `FinTM2`.

This is the classical complexity-theoretic step: (i) the relation
“`k • P = Q` with `|k|` polynomial in the input length” is in \(\mathrm{NP}\), via
double-and-add verification; (ii) under \(\mathrm{P} = \mathrm{NP}\), NP-search
self-reduces to NP-decision by bit-by-bit extension of the witness; (iii) the resulting
finder is a polynomial-time `FinTM2`. Items (i)–(iii) are **not** proved here: Mathlib has
no elliptic-curve arithmetic as a `FinTM2`, and composition of polynomial-time `FinTM2`
machines is only a `proof_wanted` at the pinned revision. -/
def Hyp_PeqNP_implies_perfect_dlog : Prop :=
  PeqNP → PerfectPolyInverter

/-- **Conditional bridge.** Under the named hypothesis `Hyp_PeqNP_implies_perfect_dlog`,
the asymptotic conjecture `A2_faithful` implies \(\mathrm{P} \neq \mathrm{NP}\).

Direction: A2 is the stronger statement. The contrapositive is the classical one: if
`P = NP`, then discrete log falls to a poly-time `FinTM2` (the hypothesis), so A2 fails.
This theorem does **not** prove `A2_faithful` and does **not** prove `PneNP`. -/
theorem A2_faithful_implies_PneNP (h : Hyp_PeqNP_implies_perfect_dlog) :
    A2_faithful → PneNP := by
  intro hA2 hPeq
  exact not_A2_of_perfect_poly_inverter (h hPeq) hA2

/-- Equivalent form: under the same hypothesis, `PeqNP` refutes `A2_faithful`. -/
theorem not_A2_of_PeqNP (h : Hyp_PeqNP_implies_perfect_dlog) (hPeq : PeqNP) :
    ¬ A2_faithful :=
  fun hA2 => A2_faithful_implies_PneNP h hA2 hPeq

end EllipticCurve_y2_x3_x2_12.A2Follow
