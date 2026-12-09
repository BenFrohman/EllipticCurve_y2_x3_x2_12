/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.LiuPass.Curve
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Random self-reducibility on the cyclic subgroup `⟨P⟩`

For an element `P` of finite order `N` of an additive commutative group, the blinding map
`r ↦ y + r • P` is a bijection `ZMod N → ⟨P⟩` for every `y ∈ ⟨P⟩`, so a uniform `r` gives a uniform
element of `⟨P⟩` and the discrete logarithm shifts by `r`. (On plain `ZMod p` this would be trivial;
here the group is the cyclic subgroup of a group such as the curve's point group.)

**Not proved here:** that the randomized wrapper preserves polynomial running time (worst-case ⇒
average-case *efficiency*). That step is not formalized in this file.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

section Blinding

variable {G : Type*} [AddCommGroup G]

/-- Discrete-log shift: `x•P + r•P = (x + r)•P` for scalars in `ZMod N`. -/
lemma blind_shift {N : ℕ} [NeZero N] (P : G) (hN : addOrderOf P = N) (x r : ZMod N) :
    x.val • P + r.val • P = (x + r).val • P := by
  rw [← add_nsmul, nsmul_eq_nsmul_iff_modEq, hN, ← ZMod.natCast_eq_natCast_iff]
  simp

/-- Recovery: subtracting `r` from the shifted discrete log recovers `x`. -/
lemma blind_recover {N : ℕ} (x r : ZMod N) : (x + r) - r = x := by ring

/-- A `ZMod N`-scalar's representative acts like the integer. -/
lemma val_smul_eq_zsmul {N : ℕ} [NeZero N] (P : G) (hN : addOrderOf P = N) (s : ℤ) :
    (s : ZMod N).val • P = s • P := by
  rw [← natCast_zsmul, zsmul_eq_zsmul_iff_modEq, hN, ← ZMod.intCast_eq_intCast_iff]
  simp

/-- The blinding map `r ↦ y + r • P` into the cyclic subgroup `⟨P⟩`. -/
def blindMap {N : ℕ} (P : G) (y : AddSubgroup.zmultiples P) (r : ZMod N) :
    AddSubgroup.zmultiples P :=
  ⟨(y : G) + r.val • P,
    AddSubgroup.add_mem _ y.2 (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples P) _)⟩

/-- Scalars with the same `ZMod N`-class are equal when the multiples agree. -/
lemma val_nsmul_inj {N : ℕ} [NeZero N] (P : G) (hN : addOrderOf P = N) {a b : ZMod N}
    (h : a.val • P = b.val • P) : a = b := by
  rw [nsmul_eq_nsmul_iff_modEq, hN] at h
  exact ZMod.val_injective N (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt a) (ZMod.val_lt b))

/-- **Bijectivity of blinding onto `⟨P⟩`** for every `y ∈ ⟨P⟩`. -/
theorem blinding_bijective {N : ℕ} [NeZero N] (P : G) (hN : addOrderOf P = N)
    (y : AddSubgroup.zmultiples P) : Function.Bijective (blindMap (N := N) P y) := by
  constructor
  · intro r₁ r₂ h
    have h' : (y : G) + r₁.val • P = (y : G) + r₂.val • P := congrArg Subtype.val h
    exact val_nsmul_inj P hN (add_left_cancel h')
  · rintro ⟨z, hz⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp y.2
    refine ⟨((m - k : ℤ) : ZMod N), Subtype.ext ?_⟩
    show (y : G) + (((m - k : ℤ) : ZMod N).val • P) = m • P
    rw [val_smul_eq_zsmul P hN, ← hk, ← add_zsmul]
    congr 1
    ring

/-- **Uniformity:** for every target `z ∈ ⟨P⟩` exactly one blinding scalar `r` maps `y` to `z`, so
`r` uniform on `ZMod N` gives `y + r • P` uniform on `⟨P⟩` (each value has probability `1 / N`). -/
theorem blinding_uniform {N : ℕ} [NeZero N] (P : G) (hN : addOrderOf P = N)
    (y z : AddSubgroup.zmultiples P) :
    (Finset.univ.filter (fun r : ZMod N => blindMap P y r = z)).card = 1 := by
  classical
  obtain ⟨r, hr, huniq⟩ := (blinding_bijective P hN y).existsUnique z
  rw [Finset.card_eq_one]
  refine ⟨r, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => huniq s h, fun h => by rw [h]; exact hr⟩

end Blinding

open EllipticCurve_y2_x3_x2_12.LiuPass in
/-- **Instantiation on the repository's curve:** for any `I : CurveInstance`, blinding by
`r ∈ ZMod (addOrderOf I.P)` is a bijection onto the cyclic subgroup `⟨I.P⟩` of `E(𝔽_p)`. -/
theorem curve_blinding_bijective (I : CurveInstance) (y : AddSubgroup.zmultiples I.P) :
    Function.Bijective (blindMap (N := addOrderOf I.P) I.P y) := by
  haveI : NeZero (addOrderOf I.P) := ⟨I.finOrd.addOrderOf_pos.ne'⟩
  exact blinding_bijective I.P rfl y

open EllipticCurve_y2_x3_x2_12.LiuPass in
/-- Uniformity on the curve's cyclic subgroup. -/
theorem curve_blinding_uniform (I : CurveInstance) (y z : AddSubgroup.zmultiples I.P) :
    (Finset.univ.filter (fun r : ZMod (addOrderOf I.P) => blindMap I.P y r = z)).card = 1 := by
  haveI : NeZero (addOrderOf I.P) := ⟨I.finOrd.addOrderOf_pos.ne'⟩
  exact blinding_uniform I.P rfl y z

-- Not formalized (no hypothesis is defined for it): that the randomized wrapper (`r ↦ y + r • P`,
-- call the average-case oracle, subtract `r`) stays polynomial-time in the TM2 cost model.

end EllipticCurve_y2_x3_x2_12.A2Follow
