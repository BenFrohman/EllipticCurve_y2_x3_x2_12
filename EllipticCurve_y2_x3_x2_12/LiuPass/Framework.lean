/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A Liu–Pass-style bridge for cyclic point generation (abstract layer)

Liu and Pass (FOCS 2020) prove: one-way functions exist if and only if time-bounded
Kolmogorov complexity `Kᵗ` is mildly hard on average. Mathlib has no Turing-machine
time bounds, no probabilistic polynomial-time adversaries and no universal machine,
so that theorem is **not** formalized here.

This file formalizes the strongest honest piece we can state over explicit structures:

* A *generation family* `F`: for every security parameter `n`, an additive group `G n`
  and a point `P n` of finite order `ord n = addOrderOf (P n)`. The point generator is
  `gen n k = k • P n`, sampled with `k` uniform on `{0, …, ord n - 1}`.
* The *generation complexity* `minDesc n Q`: the least index `k` with `k • P n = Q`.
  This is a Kolmogorov-style minimal description of `Q` relative to the fixed decoder
  `k ↦ k • P n` (not relative to a universal machine).
* Adversaries are arbitrary functions `A n : G n → ℕ`; "efficient" is an abstract class
  `C`, whose only structural requirement is closure under reduction of the output
  modulo `ord n`.
* `invSucc A n`: the probability (exact rational count) that `A` inverts the generator.
  `descSucc B n`: the probability that `B` outputs the minimal description.

Main result (`hard_iff`): for any downward-closed hardness notion `Hard` on success
sequences, `gen` is hard to invert for `C` iff `minDesc` is hard on average for `C`.
Instances: negligible success (`Negligible`, one-way) and mild hardness
(`MildlyHard`, success bounded away from `1` by an inverse polynomial).
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open scoped Classical

noncomputable section

/-- A family of cyclic point-generation instances indexed by the security parameter. -/
structure GenFamily where
  /-- The ambient group at security parameter `n`. -/
  G : ℕ → Type
  /-- Group structure on `G n`. -/
  [grp : ∀ n, AddCommGroup (G n)]
  /-- The base point at security parameter `n`. -/
  P : ∀ n, G n
  /-- The base point has finite additive order. -/
  finOrd : ∀ n, IsOfFinAddOrder (P n)

attribute [instance] GenFamily.grp

variable (F : GenFamily)

/-- `ord n = addOrderOf (P n)`, the size of the sample space `{0, …, ord n - 1}`. -/
def GenFamily.ord (n : ℕ) : ℕ := addOrderOf (F.P n)

lemma GenFamily.ord_pos (n : ℕ) : 0 < F.ord n := (F.finOrd n).addOrderOf_pos

/-- The point generator `k ↦ k • P n`. -/
def GenFamily.gen (n k : ℕ) : F.G n := k • F.P n

/-- The generation complexity of `Q`: the least `k` with `k • P n = Q` (and `0` if none).
This is the minimal description of `Q` for the fixed decoder `gen n`. -/
def GenFamily.minDesc (n : ℕ) (Q : F.G n) : ℕ :=
  if h : ∃ k, F.gen n k = Q then Nat.find h else 0

/-- An adversary: at each security parameter, a map from points to indices. -/
abbrev Adv : Type := ∀ n, F.G n → ℕ

/-- The fraction of samples `k < ord n` on which `A` returns *some* preimage of `gen n k`. -/
def invSucc (A : Adv F) (n : ℕ) : ℚ :=
  (((Finset.range (F.ord n)).filter
      (fun k => F.gen n (A n (F.gen n k)) = F.gen n k)).card : ℚ) / (F.ord n : ℚ)

/-- The fraction of samples `k < ord n` on which `B` returns the minimal description. -/
def descSucc (B : Adv F) (n : ℕ) : ℚ :=
  (((Finset.range (F.ord n)).filter
      (fun k => B n (F.gen n k) = F.minDesc n (F.gen n k))).card : ℚ) / (F.ord n : ℚ)

/-- Output reduction modulo the order of the base point. -/
def reduce (A : Adv F) : Adv F := fun n Q => A n Q % F.ord n

/-- An abstract adversary class, closed under output reduction modulo `ord n`. -/
structure AdvClass where
  /-- Membership predicate ("efficient adversaries"). -/
  mem : Adv F → Prop
  /-- Closure under reducing the output modulo `ord n`. -/
  closed_reduce : ∀ A, mem A → mem (reduce F A)

/-- Negligible: below every inverse polynomial `1 / (n + 1) ^ c` eventually. -/
def Negligible (ε : ℕ → ℚ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ 1 / ((n : ℚ) + 1) ^ c

/-- Mild hardness: success eventually at most `1 - 1 / (n + 1) ^ c` for some `c`. -/
def MildlyHard (ε : ℕ → ℚ) : Prop :=
  ∃ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ 1 - 1 / ((n : ℚ) + 1) ^ c

/-- A hardness notion is downward closed if smaller success sequences stay hard. -/
def DownwardClosed (Hard : (ℕ → ℚ) → Prop) : Prop :=
  ∀ δ ε : ℕ → ℚ, (∀ n, δ n ≤ ε n) → Hard ε → Hard δ

lemma negligible_downwardClosed : DownwardClosed Negligible := by
  intro δ ε hle h c
  obtain ⟨N, hN⟩ := h c
  exact ⟨N, fun n hn => (hle n).trans (hN n hn)⟩

lemma mildlyHard_downwardClosed : DownwardClosed MildlyHard := by
  intro δ ε hle ⟨c, N, hN⟩
  exact ⟨c, N, fun n hn => (hle n).trans (hN n hn)⟩

variable {F}

/-- For `k < ord n`, `a • P n = k • P n` iff `a % ord n = k`. -/
lemma gen_eq_gen_iff {n a k : ℕ} (hk : k < F.ord n) :
    F.gen n a = F.gen n k ↔ a % F.ord n = k := by
  unfold GenFamily.gen
  rw [(F.finOrd n).nsmul_inj_mod]
  change a % F.ord n = k % F.ord n ↔ a % F.ord n = k
  rw [Nat.mod_eq_of_lt hk]

/-- The minimal description of a sampled point `k • P n` with `k < ord n` is `k`. -/
lemma minDesc_gen {n k : ℕ} (hk : k < F.ord n) : F.minDesc n (F.gen n k) = k := by
  have hex : ∃ m, F.gen n m = F.gen n k := ⟨k, rfl⟩
  unfold GenFamily.minDesc
  rw [dif_pos hex]
  apply le_antisymm
  · exact Nat.find_min' hex rfl
  · have hspec := Nat.find_spec hex
    have hmod := (gen_eq_gen_iff hk).1 hspec
    calc k = Nat.find hex % F.ord n := hmod.symm
      _ ≤ Nat.find hex := Nat.mod_le _ _

/-- Inverting the generator is exactly computing the minimal description after reduction. -/
lemma invSucc_eq_descSucc_reduce (A : Adv F) (n : ℕ) :
    invSucc F A n = descSucc F (reduce F A) n := by
  have hset : (Finset.range (F.ord n)).filter
        (fun k => F.gen n (A n (F.gen n k)) = F.gen n k) =
      (Finset.range (F.ord n)).filter
        (fun k => reduce F A n (F.gen n k) = F.minDesc n (F.gen n k)) := by
    apply Finset.filter_congr
    intro k hk
    have hk' : k < F.ord n := Finset.mem_range.1 hk
    rw [minDesc_gen hk', gen_eq_gen_iff hk']
    rfl
  unfold invSucc descSucc
  rw [hset]

/-- Computing the minimal description is at least as hard as inverting the generator. -/
lemma descSucc_le_invSucc (B : Adv F) (n : ℕ) : descSucc F B n ≤ invSucc F B n := by
  have hsub : (Finset.range (F.ord n)).filter
        (fun k => B n (F.gen n k) = F.minDesc n (F.gen n k)) ⊆
      (Finset.range (F.ord n)).filter
        (fun k => F.gen n (B n (F.gen n k)) = F.gen n k) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    obtain ⟨hkr, h⟩ := hk
    refine ⟨hkr, ?_⟩
    rw [h, minDesc_gen (Finset.mem_range.1 hkr)]
  unfold descSucc invSucc
  have hc : ((((Finset.range (F.ord n)).filter
        (fun k => B n (F.gen n k) = F.minDesc n (F.gen n k))).card : ℕ) : ℚ) ≤
      ((((Finset.range (F.ord n)).filter
        (fun k => F.gen n (B n (F.gen n k)) = F.gen n k)).card : ℕ) : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

/-- **Liu–Pass-style bridge (abstract).** For every downward-closed hardness notion,
the point generator is hard to invert for the class `C` if and only if its generation
complexity `minDesc` is hard to compute on average for `C`. -/
theorem hard_iff (C : AdvClass F) (Hard : (ℕ → ℚ) → Prop) (hHard : DownwardClosed Hard) :
    (∀ A, C.mem A → Hard (invSucc F A)) ↔ (∀ B, C.mem B → Hard (descSucc F B)) := by
  constructor
  · intro h B hB
    exact hHard _ _ (descSucc_le_invSucc B) (h B hB)
  · intro h A hA
    have hfun : invSucc F A = descSucc F (reduce F A) :=
      funext (invSucc_eq_descSucc_reduce A)
    rw [hfun]
    exact h _ (C.closed_reduce A hA)

/-- The generator `k ↦ k • P n` is one-way against `C` (negligible inversion success). -/
def OneWay (C : AdvClass F) : Prop := ∀ A, C.mem A → Negligible (invSucc F A)

/-- Generation complexity is hard on average against `C` (negligible success). -/
def MinDescHard (C : AdvClass F) : Prop := ∀ B, C.mem B → Negligible (descSucc F B)

/-- Weak one-wayness: every adversary in `C` fails with inverse-polynomial probability. -/
def WeakOneWay (C : AdvClass F) : Prop := ∀ A, C.mem A → MildlyHard (invSucc F A)

/-- Mild average-case hardness of generation complexity, in the sense of Liu–Pass. -/
def MinDescMildlyHard (C : AdvClass F) : Prop := ∀ B, C.mem B → MildlyHard (descSucc F B)

theorem oneWay_iff_minDescHard (C : AdvClass F) : OneWay C ↔ MinDescHard C :=
  hard_iff C Negligible negligible_downwardClosed

theorem weakOneWay_iff_minDescMildlyHard (C : AdvClass F) :
    WeakOneWay C ↔ MinDescMildlyHard C :=
  hard_iff C MildlyHard mildlyHard_downwardClosed


/-! ### Non-vacuity: unbounded adversaries invert, so hardness must come from `C` -/

/-- The class of *all* adversaries (no efficiency restriction). -/
def allAdv (F : GenFamily) : AdvClass F := ⟨fun _ => True, fun _ _ => trivial⟩

/-- The exact discrete-logarithm adversary `Q ↦ minDesc n Q` inverts every sample. -/
lemma invSucc_minDesc (n : ℕ) : invSucc F (fun n Q => F.minDesc n Q) n = 1 := by
  unfold invSucc
  rw [Finset.filter_true_of_mem (fun k hk => by
      show F.gen n (F.minDesc n (F.gen n k)) = F.gen n k
      rw [minDesc_gen (Finset.mem_range.1 hk)]),
    Finset.card_range]
  exact div_self (by exact_mod_cast (F.ord_pos n).ne')

lemma not_negligible_one : ¬ Negligible (fun _ => (1 : ℚ)) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [pow_one] at h1
  have hpos : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) + 1 := by positivity
  rw [le_div_iff₀ hpos] at h1
  push_cast at h1
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  linarith

/-- Without an efficiency restriction nothing is one-way: the hypothesis `MinDescHard C`
is a genuine restriction on `C`, not a tautology. -/
theorem not_oneWay_allAdv : ¬ OneWay (allAdv F) := by
  intro h
  apply not_negligible_one
  have hA := h (fun n Q => F.minDesc n Q) trivial
  have hfun : invSucc F (fun n Q => F.minDesc n Q) = fun _ => 1 := funext invSucc_minDesc
  rwa [hfun] at hA

theorem not_minDescHard_allAdv : ¬ MinDescHard (allAdv F) :=
  fun h => not_oneWay_allAdv ((oneWay_iff_minDescHard _).2 h)

end

end LiuPass

end EllipticCurve_y2_x3_x2_12
