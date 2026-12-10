/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.Computability.Encoding
import EllipticCurve_y2_x3_x2_12.LiuPass.A2

/-!
# Faithful polynomial-time complexity classes over Mathlib's `FinTM2`

Mathlib at the pinned revision (`v4.22.0`) provides `TM2ComputableInPolyTime` but **does not**
define the languages \(\mathrm{P}\) or \(\mathrm{NP}\). This file supplies those definitions in
the same Turing-machine model already used by `LiuPass/A2.lean`, so that an implication
`(A2) ⇒ P ≠ NP` can be stated without a vacuous or ad-hoc complexity model.

* `Lang` is a set of bit strings.
* `InP L` means a single polynomial-time `FinTM2` decides membership in `L`.
* `InNP L` means there is a polynomial-time verifier `V` and a polynomial witness-length bound
  such that `x ∈ L` iff some witness of that length makes `V` accept the self-delimiting pair
  `(x, w)`.
* `PeqNP` / `PneNP` are the equality and inequality of those two classes.

These are definitions only. Nothing here proves `PneNP`. The definitions are not
definitionally `True` or `False`: they quantify over real `FinTM2` machines and languages.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing LiuPass

/-- A language over bit strings. -/
abbrev Lang := Set (List Bool)

/-- Self-delimiting pairing of two bit strings: `|x|` in the `sdNat` code, then `x`, then `w`. -/
def pairBits (x w : List Bool) : List Bool :=
  sdNat x.length ++ x ++ w

/-- `L` is decided by one polynomial-time Turing machine. -/
def DecidesInPolyTime (L : Lang) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool f) ∧
    ∀ x, x ∈ L ↔ f x = true

/-- The class \(\mathrm{P}\): languages decided in polynomial time on a `FinTM2`. -/
def InP (L : Lang) : Prop := DecidesInPolyTime L

/-- The class \(\mathrm{NP}\): languages with a polynomial-time verifier and a polynomial
witness-length bound, over the pairing `pairBits`. -/
def InNP (L : Lang) : Prop :=
  ∃ V : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime finEncodingListBool finEncodingBoolBool V) ∧
    ∃ c : ℕ, ∀ x, x ∈ L ↔ ∃ w, w.length ≤ (x.length + 1) ^ c ∧ V (pairBits x w) = true

/-- \(\mathrm{P} = \mathrm{NP}\): every NP language is in P. -/
def PeqNP : Prop := ∀ L : Lang, InNP L → InP L

/-- \(\mathrm{P} \neq \mathrm{NP}\). -/
def PneNP : Prop := ¬ PeqNP

/-- `PneNP` is exactly the negation of `PeqNP` (unfolding only). -/
theorem PneNP_iff : PneNP ↔ ¬ PeqNP := Iff.rfl

end EllipticCurve_y2_x3_x2_12.A2Follow
