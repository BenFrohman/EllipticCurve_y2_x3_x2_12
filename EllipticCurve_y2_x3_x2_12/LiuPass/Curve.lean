/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.DivMod
import EllipticCurve_y2_x3_x2_12.LiuPass.Framework

/-!
# The Liu–Pass-style bridge on reductions of `E : y² = x³ + x² − 12`

`E` has Weierstrass coefficients `[a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, −12]`.
External data (evidence only, not kernel-checked here): LMFDB label `240.d7`, Cremona
`240d1`, conductor `N = 240 = 2⁴·3·5`, `j = −1/15`, rank `0`, `E(ℚ)_tors ≅ ℤ/2ℤ`.

Kernel-checked here:
* `E_Δ` : `Δ(E) = −61440 = −2¹²·3·5` over every commutative ring;
* `E_Δ_ne_zero` : `Δ(E) ≠ 0` in `𝔽_p` whenever `p ∤ 30` (good reduction);
* `addOrderOf_T₂` : `T₂ = (2, 0)` is a point of exact order `2` on `E(F)` whenever
  `2 ≠ 0` in `F` (in particular in `E(ℚ)` and in `E(𝔽_p)`, `p` odd);
* `E(𝔽_p)` is finite, so every base point has finite order;
* `liuPass_style_equivalence` : the abstract bridge of `Framework.lean`, specialised to
  the point generator `k ↦ k • Pₙ` on `E(𝔽_{pₙ})`.

Not checked: the rank of `E(ℚ)`, the full torsion subgroup, and any statement about
polynomial time. The rank-`0` property plays no role in the proofs.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open WeierstrassCurve WeierstrassCurve.Affine

/-- `E : y² = x³ + x² − 12`. -/
def E (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := -12

/-- The discriminant of `E` is `−61440 = −2¹²·3·5`. -/
theorem E_Δ (R : Type*) [CommRing R] : (E R).Δ = -61440 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, E]
  ring

/-- `E` has good reduction at every prime `p ∤ 30`. -/
theorem E_Δ_ne_zero (p : ℕ) [Fact p.Prime] (hgood : ¬ p ∣ 30) : (E (ZMod p)).Δ ≠ 0 := by
  rw [E_Δ, neg_ne_zero]
  have h : ((61440 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    apply hgood
    have hp : p.Prime := Fact.out
    have h61440 : (61440 : ℕ) = 2 ^ 12 * 3 * 5 := by norm_num
    rw [h61440] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact dvd_trans (hp.dvd_of_dvd_pow h2) (by norm_num)
      · exact dvd_trans h2 (by norm_num)
    · exact dvd_trans h1 (by norm_num)
  exact_mod_cast h

/-- `(2, 0)` is a nonsingular point of `E` over any field with `2 ≠ 0`. -/
theorem nonsingular_two_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (E F).toAffine.Nonsingular 2 0 := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [equation_iff']
    simp only [E, WeierstrassCurve.toAffine]
    ring
  · simp only [E, WeierstrassCurve.toAffine]
    have h16 : (0 : F) * 0 - (3 * 2 ^ 2 + 2 * 1 * 2 + 0) = -(2 ^ 4) := by ring
    rw [h16]
    exact neg_ne_zero.2 (pow_ne_zero _ h2)

/-- The rational `2`-torsion point `T₂ = (2, 0)`. -/
def T₂ (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : (E F).toAffine.Point :=
  .some (nonsingular_two_zero h2)

theorem T₂_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) : T₂ F h2 ≠ 0 :=
  Point.some_ne_zero _

theorem T₂_add_self {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    T₂ F h2 + T₂ F h2 = 0 :=
  Point.add_self_of_Y_eq (by simp [E])

/-- `T₂ = (2, 0)` has exact order `2`. -/
theorem addOrderOf_T₂ {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    addOrderOf (T₂ F h2) = 2 :=
  addOrderOf_eq_prime (by rw [two_nsmul]; exact T₂_add_self h2) (T₂_ne_zero h2)

/-- In particular `(2, 0) ∈ E(ℚ)` has order `2`. -/
theorem addOrderOf_T₂_rat : addOrderOf (T₂ ℚ two_ne_zero) = 2 := addOrderOf_T₂ _

/-- Affine coordinates of a point, `none` for the point at infinity. -/
def pointCoords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    W.Point → Option (F × F)
  | .zero => none
  | @Point.some _ _ _ x y _ => some (x, y)

lemma pointCoords_injective {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    Function.Injective (pointCoords (W := W)) := by
  rintro (_ | @⟨x₁, y₁, h₁⟩) (_ | @⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointCoords] at h
  · simp [pointCoords] at h
  · simp only [pointCoords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- Over a finite field the group of points is finite. -/
instance point_finite {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    Finite W.Point := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  exact Finite.of_injective _ pointCoords_injective

/-- An instance of point generation: a prime `p ∤ 30` and a base point `P ∈ E(𝔽_p)`. -/
structure CurveInstance where
  /-- The prime. -/
  p : ℕ
  /-- Primality of `p`. -/
  [hp : Fact p.Prime]
  /-- Good reduction: `p ∤ 2·3·5`. -/
  good : ¬ p ∣ 30
  /-- The base point. -/
  P : (E (ZMod p)).toAffine.Point

attribute [instance] CurveInstance.hp

lemma CurveInstance.finOrd (I : CurveInstance) : IsOfFinAddOrder I.P := by
  haveI : NeZero I.p := ⟨I.hp.out.ne_zero⟩
  exact isOfFinAddOrder_of_finite _

/-- Point generation on `E(𝔽_{pₙ})`: at parameter `n`, `k ↦ k • Pₙ`. -/
def curveFamily (I : ℕ → CurveInstance) : GenFamily where
  G n := (E (ZMod (I n).p)).toAffine.Point
  grp _ := inferInstance
  P n := (I n).P
  finOrd n := (I n).finOrd

/-- **Liu–Pass-style equivalence on `E : y² = x³ + x² − 12`.** For any sequence of good
primes `pₙ` with base points `Pₙ ∈ E(𝔽_{pₙ})` and any adversary class `C` closed under
reduction of outputs mod `ord Pₙ`: the point generator `k ↦ k • Pₙ` is one-way against
`C` iff computing the minimal generation index `minDesc` is hard on average for `C`. -/
theorem liuPass_style_equivalence (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I)) :
    OneWay C ↔ MinDescHard C :=
  oneWay_iff_minDescHard C

/-- The conditional bridge: the only hypothesis is the average-case hardness `hHard`. -/
theorem oneWay_of_minDescHard (I : ℕ → CurveInstance) (C : AdvClass (curveFamily I))
    (hHard : MinDescHard C) : OneWay C :=
  (liuPass_style_equivalence I C).2 hHard

/-- Mild (Liu–Pass) hardness of `minDesc` is equivalent to weak one-wayness. -/
theorem liuPass_style_equivalence_mild (I : ℕ → CurveInstance)
    (C : AdvClass (curveFamily I)) : WeakOneWay C ↔ MinDescMildlyHard C :=
  weakOneWay_iff_minDescMildlyHard C

/-- Non-vacuity on the curve: against unbounded adversaries nothing is one-way. -/
theorem not_oneWay_allAdv_curve (I : ℕ → CurveInstance) :
    ¬ OneWay (allAdv (curveFamily I)) :=
  not_oneWay_allAdv

/-- `7` is prime. A local instance, so that statements elsewhere never pick it up. -/
local instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A concrete instance: `p = 7`, base point `(2, 0) ∈ E(𝔽₇)`. -/
def instanceSeven : CurveInstance where
  p := 7
  good := by decide
  P := T₂ (ZMod 7) (by decide)

end LiuPass

end EllipticCurve_y2_x3_x2_12
