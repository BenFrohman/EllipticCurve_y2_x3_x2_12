/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Unconditional sanity checks (counting only)

These are **information-theoretic counting facts**, not computational hardness:

* `image_preimage_exists`: every `G x` has a preimage (witness existence);
* `card_KtCompressible_le`: pigeonhole, at most `2 ^ s` strings of length `m` are the image of a
  decompressor with an `s`-bit seed (a counting bound only; no time bound is modelled here);
* `uniform_inversion_bound`: for a uniform `y`, any `f` inverts `G` with probability at most
  `2 ^ n / 2 ^ m`;
* `inverter_gives_distinguisher_advantage`: the counting form of "inverter ⇒ distinguisher",
  `ε - 2^n/2^m ≤ Pr[D(G x)] - Pr[D(y)]` for `D y := decide (G (f y) = y)`. That `D` is
  polynomial-time is **not** part of this file (see `TM2Hyp.lean`).
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

/-- `n`-bit strings, as `Fin (2 ^ n)`. -/
abbrev Bits (n : ℕ) : Type := Fin (2 ^ n)

/-- A decompressor from `s`-bit seeds to `m`-bit strings (counting model only). -/
structure KtWitness (m s : ℕ) where
  decomp : Bits s → Bits m

/-- The strings produced by the decompressor. -/
def KtCompressible {m s : ℕ} (M : KtWitness m s) : Finset (Bits m) :=
  Finset.univ.image M.decomp

/-- Witness existence: every `G x` has a preimage. -/
theorem image_preimage_exists {n m : ℕ} (G : Bits n → Bits m) (x : Bits n) :
    ∃ w : Bits n, G w = G x :=
  ⟨x, rfl⟩

/-- Pigeonhole: at most `2 ^ s` strings are compressible to `s` bits (counting only). -/
theorem card_KtCompressible_le {m s : ℕ} (M : KtWitness m s) :
    (KtCompressible M).card ≤ 2 ^ s := by
  calc (KtCompressible M).card = (Finset.univ.image M.decomp).card := rfl
    _ ≤ (Finset.univ : Finset (Bits s)).card := Finset.card_image_le
    _ = 2 ^ s := by simp [Fintype.card_fin]

/-- Every `y` inverted by `f` is in the image of `G`. -/
theorem inverter_implies_compressible {n m : ℕ} (G : Bits n → Bits m) (f : Bits m → Bits n)
    (Good : Finset (Bits m)) (h_inv : ∀ y ∈ Good, G (f y) = y) :
    Good ⊆ KtCompressible ⟨G⟩ := by
  intro y hy
  simp only [KtCompressible, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨f y, h_inv y hy⟩

/-- Uniform-input baseline (information-theoretic only, not computational hardness). -/
theorem uniform_inversion_bound {n m : ℕ} (G : Bits n → Bits m) (f : Bits m → Bits n) :
    ((Finset.univ.filter (fun y => G (f y) = y)).card : ℚ) / (2 ^ m : ℚ) ≤
      (2 ^ n : ℚ) / (2 ^ m : ℚ) := by
  have h_sub : Finset.univ.filter (fun y => G (f y) = y) ⊆ KtCompressible ⟨G⟩ :=
    inverter_implies_compressible G f _ (fun y hy => (Finset.mem_filter.mp hy).2)
  have h_card : (Finset.univ.filter (fun y => G (f y) = y)).card ≤ 2 ^ n :=
    le_trans (Finset.card_le_card h_sub) (card_KtCompressible_le ⟨G⟩)
  have h_card' : ((Finset.univ.filter (fun y => G (f y) = y)).card : ℚ) ≤ (2 : ℚ) ^ n := by
    exact_mod_cast h_card
  gcongr

/-- Counting form of "inverter ⇒ distinguisher": with `D y := decide (G (f y) = y)`, the advantage
of `D` between `G x` (`x` uniform) and uniform `y` is at least `ε - 2^n/2^m`. -/
theorem inverter_gives_distinguisher_advantage {n m : ℕ} (G : Bits n → Bits m)
    (f : Bits m → Bits n) (ε : ℚ)
    (h_img_succ : ε ≤
      ((Finset.univ.filter (fun x : Bits n => G (f (G x)) = G x)).card : ℚ) / (2 ^ n : ℚ)) :
    ε - (2 ^ n : ℚ) / (2 ^ m : ℚ) ≤
      (((Finset.univ.filter (fun x : Bits n => G (f (G x)) = G x)).card : ℚ) / (2 ^ n : ℚ)) -
      (((Finset.univ.filter (fun y : Bits m => G (f y) = y)).card : ℚ) / (2 ^ m : ℚ)) := by
  have h_unif := uniform_inversion_bound G f
  linarith

end EllipticCurve_y2_x3_x2_12.A2Follow
