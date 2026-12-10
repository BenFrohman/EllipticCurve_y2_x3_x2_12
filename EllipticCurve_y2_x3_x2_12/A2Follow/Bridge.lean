/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.Complexity
import EllipticCurve_y2_x3_x2_12.LiuPass.A2
import EllipticCurve_y2_x3_x2_12.LiuPass.A2Audit
import EllipticCurve_y2_x3_x2_12.A2Follow.TM2Hyp

/-!
# Logical core toward `(A2) ⇒ P ≠ NP`, with machine facts as separate open Props

## Asymptotic (A2)

`A2_faithful` (from `LiuPass/A2.lean`) is already a statement about a **family**
`I : ℕ → CurveInstance`, indexed by a security parameter, against polynomial-time
`FinTM2` adversaries. It is not a single-group claim. This file uses that definition
unchanged.

## Non-vacuity (already in the repository)

* `not_oneWay_allAdv` / `not_A2_for_of_bounded` / `not_A2_for_seven`: without an efficiency
  restriction, or on any bounded-order family, (A2) fails. So `A2_faithful` is not a
  vacuous `True`, and a single fixed `(p, P)` cannot witness it.
* `polyClass_nonempty`: the adversary class is inhabited.

## What this file proves unconditionally

* `PerfectPolyInverter` and `not_A2_of_perfect_poly_inverter`: a perfect poly-time inverter
  on every samplable family refutes `A2_faithful`.

## What is **not** proved here (separate named open Props)

Mathlib at `v4.22.0` has `proof_wanted TM2ComputableInPolyTime.comp` and no elliptic-curve
arithmetic as a `FinTM2`. The following are ordinary `Prop`s, never axioms, never `sorry`:

* `Hyp_DL_bit_decision_in_NP`: the bit-decision discrete-log language is in `InNP`
  (requires a polynomial-time `FinTM2` verifier for double-and-add). **Must be proved,
  not assumed, before any public claim that A2 ⇒ P≠NP is a faithful theorem.**
* `Hyp_PolyTimeComp`: composition of poly-time `FinTM2`s (`PolyTimeComp` from `TM2Hyp`).
* `Hyp_NP_search_self_reduces`: under `PeqNP`, NP-search self-reduces to a poly-time finder.

Until `Hyp_DL_bit_decision_in_NP` is a theorem, this repository does **not** claim a
kernel-checked implication `A2_faithful → PneNP`.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing LiuPass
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

/-- **Sanity: (A2) is not a vacuous single-group claim.** The constant family at `p = 7`,
`P = (2, 0)` does not satisfy `A2_for`, so a single fixed curve instance cannot witness
`A2_faithful`. -/
theorem A2_for_seven_fails : ¬ A2_for (fun _ => instanceSeven) :=
  not_A2_for_seven

/-- **Sanity: unbounded adversaries are not one-way.** Hardness must come from the
efficiency class. -/
theorem A2_requires_efficiency (I : ℕ → CurveInstance) :
    ¬ OneWay (allAdv (curveFamily I)) :=
  not_oneWay_allAdv_curve I

/-! ### Open machine facts (not proved; size estimates in `docs/A2_BRIDGE_PLAN.md`) -/

/-- **Open (must be proved for a faithful bridge).** The bit-decision discrete-log language
— inputs encoding `(1ⁿ, p, P, Q)` for which the discrete log exists with a poly-bounded
witness — is in `InNP`, via a polynomial-time `FinTM2` verifier implementing double-and-add
on `E(𝔽_p)`.

This is **not** discharged. Mathlib has no EC arithmetic as a `FinTM2`. -/
def Hyp_DL_bit_decision_in_NP : Prop :=
  ∃ L : Lang, InNP L ∧
    ∀ (I : ℕ → CurveInstance), Samplable I →
      ∀ n (Q : (curveFamily I).G n),
        (∃ k, k < (curveFamily I).ord n ∧ (curveFamily I).gen n k = Q) →
          advInput I n Q ∈ L

/-- **Open.** Sequential composition of polynomial-time `FinTM2` machines
(Mathlib `proof_wanted TM2ComputableInPolyTime.comp`). -/
def Hyp_PolyTimeComp : Prop := PolyTimeComp

/-- **Open.** Under `PeqNP`, every language in `InNP` has a polynomial-time witness finder
(search-to-decision / bit-by-bit self-reduction), realized as a `FinTM2`. Needs
`Hyp_PolyTimeComp` and polynomially many composed calls.

Concrete form: a finder `f` such that whenever `x ∈ L`, the string `f x` is a witness
accepted by some fixed poly-time verifier for `L` (the same shape as `InNP`). -/
def Hyp_NP_search_self_reduces : Prop :=
  PeqNP →
    ∀ L : Lang, InNP L →
      ∃ f : List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingListBool f) ∧
        ∀ x, x ∈ L →
          ∃ V : List Bool → Bool,
            Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool V) ∧
            ∃ c : ℕ, V (pairBits x (f x)) = true ∧ (f x).length ≤ (x.length + 1) ^ c

/-- **Open packaging (not a substitute for proving the pieces).** If the three open machine
facts above are theorems, then `PeqNP` yields a perfect poly-time discrete-log inverter.

This Prop is the classical complexity argument stated as a single implication. It is
**not** proved; proving it is exactly the remaining FinTM2 work. -/
def Hyp_machine_bridge : Prop :=
  Hyp_DL_bit_decision_in_NP → Hyp_PolyTimeComp → Hyp_NP_search_self_reduces →
    (PeqNP → PerfectPolyInverter)

/-- Under the full machine bridge (itself unproved), `A2_faithful` implies `PneNP`.

**Status:** the logical step `PerfectPolyInverter → ¬A2_faithful` is proved
(`not_A2_of_perfect_poly_inverter`). The hypothesis `Hyp_machine_bridge` is **not** proved
and in particular assumes nothing is smuggled: `Hyp_DL_bit_decision_in_NP` must become a
real theorem before this is a faithful public result. -/
theorem A2_faithful_implies_PneNP_of_machine_bridge
    (hBridge : Hyp_machine_bridge)
    (hNP : Hyp_DL_bit_decision_in_NP)
    (hComp : Hyp_PolyTimeComp)
    (hSearch : Hyp_NP_search_self_reduces) :
    A2_faithful → PneNP := by
  intro hA2 hPeq
  exact not_A2_of_perfect_poly_inverter (hBridge hNP hComp hSearch hPeq) hA2

end EllipticCurve_y2_x3_x2_12.A2Follow
