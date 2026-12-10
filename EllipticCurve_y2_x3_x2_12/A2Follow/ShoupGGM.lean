/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.GetD
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# Shoup's generic-group lower bound for discrete logarithms (Maurer's handle model)

This file proves, for a prime `p`:

* (a) `linear_forms_agree_le_one`: two distinct linear forms `a X + b` over `ZMod p` agree on at
  most one point;
* (b) `card_collisionSecrets_le`: for any `m` linear forms, at most `m.choose 2` secrets make two
  *distinct* forms collide (`card_collisionSecrets_le_of_injective`: the pairwise-distinct case);
* (c) `prob_collision_le`, `prob_collision_le_sq`: for a uniform secret `x`, the probability of a
  collision is at most `m.choose 2 / p`, and for `m = q + 2` at most `(q + 2)² / (2 p)`;
* (d) `prob_dlog_success_le`, `prob_dlog_success_le_sq`: every deterministic generic algorithm
  that adaptively makes `q` oracle queries in Maurer's handle model outputs the uniform secret
  `x` with probability at most `((q + 2).choose 2 + 1) / p ≤ (q + 2)² / (2 p)`.

## The model (d)

The oracle keeps a table of elements of the additive group `ZMod p`, initially `[1, x]` (the
generator and the challenge `x · 1`). The algorithm never sees table entries. At each of its `q`
steps it chooses, from what it has seen so far, two handles `i, j` and scalars `a, b`; the
oracle appends `a · Tᵢ + b · Tⱼ` and tells the algorithm, for every earlier entry, whether it
equals the new one (so the algorithm learns the full equality pattern of the table, which is all
that Shoup's random labels reveal). At the end it outputs a guess. A query `a · Tᵢ + b · Tⱼ`
includes the group operation (`a = b = 1`), inversion and scalar multiplication at unit cost, so
the class of algorithms is at least as large as in the usual model. Out-of-range handles read
`0`.

## Scope (what this is NOT)

The bound limits **generic** algorithms only, i.e. algorithms that touch group elements solely
through this oracle. It says nothing about algorithms that use a concrete representation, such
as the coordinates of points on `y² = x³ + x² − 12`. It therefore does not prove (A2), does not
prove that any concrete discrete-logarithm problem is hard, and says nothing about P versus NP.
Algorithms are deterministic here; a randomized generic algorithm is an average of deterministic
ones, but that averaging step is not formalized.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

namespace Shoup

open Finset

/-- Value at `x` of the linear form `f.1 · X + f.2`. -/
def ev {p : ℕ} (x : ZMod p) (f : ZMod p × ZMod p) : ZMod p := f.1 * x + f.2

variable {p : ℕ} [Fact p.Prime]

/-! ### (a) Two distinct linear forms agree on at most one point -/

/-- (a) Distinct linear forms over `ZMod p` agree on at most one point. -/
theorem linear_forms_agree_le_one (u v : ZMod p × ZMod p) (h : u ≠ v) :
    (univ.filter (fun x : ZMod p => ev x u = ev x v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev] at hs ht
  by_cases h1 : u.1 = v.1
  · exfalso
    apply h
    have h2 : u.2 = v.2 := by
      rw [h1] at hs
      exact add_left_cancel hs
    exact Prod.ext h1 h2
  · have hne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr h1
    have e1 : (u.1 - v.1) * s = v.2 - u.2 := by linear_combination hs
    have e2 : (u.1 - v.1) * t = v.2 - u.2 := by linear_combination ht
    exact mul_left_cancel₀ hne (e1.trans e2.symm)

/-! ### (b) Collision counting -/

open Classical in
/-- Secrets at which two distinct forms of the list `L` take the same value. -/
noncomputable def collisionSecrets {m : ℕ} (L : Fin m → ZMod p × ZMod p) : Finset (ZMod p) :=
  univ.filter (fun x => ∃ i j : Fin m, i < j ∧ L i ≠ L j ∧ ev x (L i) = ev x (L j))

/-- The ordered pairs `i < j` of `Fin m` number at most `m.choose 2`. -/
theorem card_pairs_lt_le (m : ℕ) :
    (univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2)).card ≤ m.choose 2 := by
  classical
  have hS := Sym2.card_image_offDiag (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at hS
  rw [← hS]
  refine Finset.card_le_card_of_injOn (fun ij => Sym2.mk ij) ?_ ?_
  · intro ij hij
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hij
    simp only [coe_image, Set.mem_image, mem_coe, mem_offDiag, mem_univ, true_and]
    exact ⟨ij, ne_of_lt hij, rfl⟩
  · intro ij hij kl hkl he
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hij hkl
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · exfalso
      have := h.1 ▸ h.2 ▸ hkl
      exact lt_asymm hij this

/-- (b) For any `m` linear forms, at most `m.choose 2` secrets make two distinct forms collide. -/
theorem card_collisionSecrets_le {m : ℕ} (L : Fin m → ZMod p × ZMod p) :
    (collisionSecrets L).card ≤ m.choose 2 := by
  classical
  set P := univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2)
  have hsub : collisionSecrets L ⊆ P.biUnion (fun ij => univ.filter
      (fun x : ZMod p => L ij.1 ≠ L ij.2 ∧ ev x (L ij.1) = ev x (L ij.2))) := by
    intro x hx
    simp only [collisionSecrets, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, j, hij, hne, hx⟩ := hx
    simp only [mem_biUnion, P, mem_filter, mem_univ, true_and]
    exact ⟨(i, j), hij, hne, hx⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun ij _ => ?_)).trans ((by simp : ∑ _ij ∈ P, 1 = P.card).le.trans
    (card_pairs_lt_le m))
  by_cases h : L ij.1 = L ij.2
  · simp [h]
  · refine le_trans (le_of_eq ?_) (linear_forms_agree_le_one _ _ h)
    congr 1
    ext x
    simp [h]

/-- (b) For pairwise distinct forms: at most `m.choose 2` secrets make some pair collide. -/
theorem card_collisionSecrets_le_of_injective {m : ℕ} (L : Fin m → ZMod p × ZMod p)
    (hL : Function.Injective L) :
    (univ.filter (fun x : ZMod p => ∃ i j : Fin m, i < j ∧ ev x (L i) = ev x (L j))).card ≤
      m.choose 2 := by
  classical
  refine le_trans (card_le_card ?_) (card_collisionSecrets_le L)
  intro x hx
  simp only [collisionSecrets, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨i, j, hij, h⟩ := hx
  exact ⟨i, j, hij, fun he => (ne_of_lt hij) (hL he), h⟩

/-! ### (c) Probability of a collision for a uniform secret -/

open ENNReal in
/-- (c) For a uniform secret `x ∈ ZMod p`, the probability that two distinct forms of `L`
collide at `x` is at most `m.choose 2 / p`. -/
theorem prob_collision_le {m : ℕ} (L : Fin m → ZMod p × ZMod p) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {x | ∃ i j : Fin m, i < j ∧ L i ≠ L j ∧ ev x (L i) = ev x (L j)} ≤
      (m.choose 2 : ℝ≥0∞) / p := by
  classical
  have hs : {x | ∃ i j : Fin m, i < j ∧ L i ≠ L j ∧ ev x (L i) = ev x (L j)} =
      ((collisionSecrets L : Finset (ZMod p)) : Set (ZMod p)) := by
    ext x; simp [collisionSecrets]
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, ZMod.card]
  gcongr
  exact_mod_cast card_collisionSecrets_le L

/-- `2 · (q + 2).choose 2 = (q + 2) (q + 1)`. -/
theorem two_mul_choose_two (q : ℕ) : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by
  have h := Nat.succ_mul_choose_eq (q + 1) 1
  rw [Nat.choose_one_right] at h
  linarith

/-- (c) With `q + 2` forms (the transcript of `q` queries), the collision probability for a
uniform secret is at most `(q + 2)² / (2 p)`. -/
theorem prob_collision_le_sq (q : ℕ) (L : Fin (q + 2) → ZMod p × ZMod p) :
    ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {x | ∃ i j : Fin (q + 2), i < j ∧ L i ≠ L j ∧ ev x (L i) = ev x (L j)}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := prob_collision_le L
  have hfin : ((q + 2).choose 2 : ENNReal) / p ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin h1) hfin).mpr h1
  refine h2.trans ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hc : ((q + 2).choose 2 : ℝ) * 2 = ((q : ℝ) + 2) * ((q : ℝ) + 1) := by
    have := two_mul_choose_two q
    have : ((2 * (q + 2).choose 2 : ℕ) : ℝ) = (((q + 2) * (q + 1) : ℕ) : ℝ) := by rw [this]
    push_cast at this
    linarith
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith

/-! ### (d) Generic algorithms in Maurer's handle model -/

/-- The oracle's reply when `v` is appended to the table `T`: for each earlier entry, whether it
equals `v`. -/
def answer {α : Type*} [DecidableEq α] (T : List α) (v : α) : List Bool :=
  T.map (fun u => decide (u = v))

/-- Append `v` to the table and record the oracle's reply in the view. -/
def push {α : Type*} [DecidableEq α] (s : List α × List (List Bool)) (v : α) :
    List α × List (List Bool) :=
  (s.1 ++ [v], s.2 ++ [answer s.1 v])

/-- A deterministic generic algorithm: from the replies seen so far (its *view*) it chooses the
next query `(i, j, a, b)`, asking the oracle to append `a · Tᵢ + b · Tⱼ`; from its final view it
outputs a guess. -/
structure GenericAlg (p : ℕ) where
  /-- next query `(i, j, a, b)` as a function of the view -/
  query : List (List Bool) → ℕ × ℕ × ZMod p × ZMod p
  /-- final output as a function of the view -/
  guess : List (List Bool) → ZMod p

/-- The interaction on an abstract table with entries in `α`: `comb a b u v` is the new entry,
`d` the value read at an out-of-range handle, `g` and `h` the two initial entries. Returns the
table and the view after `k` queries. -/
def run {α : Type*} [DecidableEq α] (A : GenericAlg p) (comb : ZMod p → ZMod p → α → α → α)
    (d g h : α) : ℕ → List α × List (List Bool)
  | 0 => push (push ([], []) g) h
  | k + 1 =>
    push (run A comb d g h k)
      (comb (A.query (run A comb d g h k).2).2.2.1 (A.query (run A comb d g h k).2).2.2.2
        ((run A comb d g h k).1.getD (A.query (run A comb d g h k).2).1 d)
        ((run A comb d g h k).1.getD (A.query (run A comb d g h k).2).2.1 d))

/-- The real experiment on secret `x`: the table holds group elements `1, x, …` of `ZMod p`. -/
def realRun (A : GenericAlg p) (x : ZMod p) (q : ℕ) : List (ZMod p) × List (List Bool) :=
  run A (fun a b u v => a * u + b * v) 0 1 x q

/-- The simulated experiment: the table holds linear forms (`(1, 0)` is `X`, `(0, 1)` is `1`);
it does not depend on the secret. -/
def simRun (A : GenericAlg p) (q : ℕ) : List (ZMod p × ZMod p) × List (List Bool) :=
  run A (fun a b u v => (a * u.1 + b * v.1, a * u.2 + b * v.2)) (0, 0) (0, 1) (1, 0) q

/-- The algorithm's output in the real experiment with secret `x` after `q` queries. -/
def output (A : GenericAlg p) (x : ZMod p) (q : ℕ) : ZMod p := A.guess (realRun A x q).2

omit [Fact p.Prime] in
theorem run_length {α : Type*} [DecidableEq α] (A : GenericAlg p)
    (comb : ZMod p → ZMod p → α → α → α) (d g h : α) (k : ℕ) :
    (run A comb d g h k).1.length = k + 2 := by
  induction k with
  | zero => simp [run, push]
  | succ k ih => simp [run, push, ih]

omit [Fact p.Prime] in
theorem run_mono {α : Type*} [DecidableEq α] (A : GenericAlg p)
    (comb : ZMod p → ZMod p → α → α → α) (d g h : α) (k : ℕ) {u : α}
    (hu : u ∈ (run A comb d g h k).1) : u ∈ (run A comb d g h (k + 1)).1 := by
  simp only [run, push, List.mem_append]
  exact Or.inl hu

theorem push_map {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : β → α)
    (s : List β × List (List Bool)) (v : β)
    (hinj : ∀ u ∈ (push s v).1, ∀ w ∈ (push s v).1, φ u = φ w → u = w) :
    push (s.1.map φ, s.2) (φ v) = ((push s v).1.map φ, (push s v).2) := by
  simp only [push, answer, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Prod.mk.injEq, true_and]
  congr 2
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply]
  have hu' : u ∈ (push s v).1 := by simp [push, hu]
  have hv' : v ∈ (push s v).1 := by simp [push]
  exact decide_eq_decide.mpr ⟨hinj u hu' v hv', fun h => h ▸ rfl⟩

omit [Fact p.Prime] in
/-- Simulation lemma: if `φ` commutes with the operations and is injective on the final
table of the `β`-run, then the `α`-run is the image of the `β`-run, with the same view. -/
theorem run_map {α β : Type*} [DecidableEq α] [DecidableEq β] (A : GenericAlg p)
    (combα : ZMod p → ZMod p → α → α → α) (dα gα hα : α)
    (combβ : ZMod p → ZMod p → β → β → β) (dβ gβ hβ : β) (φ : β → α)
    (hcomb : ∀ a b u v, φ (combβ a b u v) = combα a b (φ u) (φ v))
    (hd : φ dβ = dα) (hg : φ gβ = gα) (hh : φ hβ = hα) (k : ℕ)
    (hinj : ∀ u ∈ (run A combβ dβ gβ hβ k).1, ∀ w ∈ (run A combβ dβ gβ hβ k).1,
      φ u = φ w → u = w) :
    run A combα dα gα hα k =
      ((run A combβ dβ gβ hβ k).1.map φ, (run A combβ dβ gβ hβ k).2) := by
  induction k with
  | zero =>
    have h0 : (([] : List α), ([] : List (List Bool))) = (([] : List β).map φ, []) := rfl
    have hinj1 : ∀ u ∈ (push ([], []) gβ).1, ∀ w ∈ (push ([], []) gβ).1, φ u = φ w → u = w := by
      intro u hu w hw
      exact hinj u (by simp [run, push] at hu ⊢; simp [hu]) w
        (by simp [run, push] at hw ⊢; simp [hw])
    show push (push ([], []) gα) hα = _
    rw [← hg, ← hh, h0, push_map φ _ _ hinj1, push_map φ _ _ hinj]
    rfl
  | succ k ih =>
    have hinjk : ∀ u ∈ (run A combβ dβ gβ hβ k).1, ∀ w ∈ (run A combβ dβ gβ hβ k).1,
        φ u = φ w → u = w := fun u hu w hw => hinj u (run_mono A _ _ _ _ k hu) w
          (run_mono A _ _ _ _ k hw)
    have e := ih hinjk
    show push (run A combα dα gα hα k) _ = _
    rw [e]
    simp only
    rw [← hd, List.getD_map, List.getD_map, ← hcomb]
    exact push_map φ _ _ hinj

/-- The real run is the evaluation of the simulated run, as long as no two distinct forms of the
simulated table collide at `x`. -/
theorem realRun_eq_of_noCollision (A : GenericAlg p) (x : ZMod p) (q : ℕ)
    (hx : ∀ u ∈ (simRun A q).1, ∀ w ∈ (simRun A q).1, ev x u = ev x w → u = w) :
    realRun A x q = ((simRun A q).1.map (ev x), (simRun A q).2) := by
  refine run_map A _ 0 1 x _ (0, 0) (0, 1) (1, 0) (ev x) ?_ ?_ ?_ ?_ q hx
  · intro a b u v; simp only [ev]; ring
  · simp [ev]
  · simp [ev]
  · simp [ev]

/-- (d), counting form: at most `(q + 2).choose 2 + 1` secrets are recovered. -/
theorem card_dlog_success_le (A : GenericAlg p) (q : ℕ) :
    (univ.filter (fun x : ZMod p => output A x q = x)).card ≤ (q + 2).choose 2 + 1 := by
  classical
  set T := (simRun A q).1 with hT
  have hlen : T.length = q + 2 := run_length A _ _ _ _ q
  let L : Fin T.length → ZMod p × ZMod p := fun i => T.get i
  have hsub : univ.filter (fun x : ZMod p => output A x q = x) ⊆
      collisionSecrets L ∪ {A.guess (simRun A q).2} := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    by_cases hc : ∀ u ∈ T, ∀ w ∈ T, ev x u = ev x w → u = w
    · refine mem_union_right _ (mem_singleton.mpr ?_)
      rw [← hx, output, realRun_eq_of_noCollision A x q hc]
    · refine mem_union_left _ ?_
      push_neg at hc
      obtain ⟨u, hu, w, hw, he, hne⟩ := hc
      obtain ⟨i, rfl⟩ := List.get_of_mem hu
      obtain ⟨j, rfl⟩ := List.get_of_mem hw
      simp only [collisionSecrets, mem_filter, mem_univ, true_and]
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨i, j, h, hne, he⟩
      · exact absurd (by rw [h]) hne
      · exact ⟨j, i, h, fun e => hne e.symm, he.symm⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  have h1 := card_collisionSecrets_le L
  have h2 : T.length.choose 2 = (q + 2).choose 2 := by rw [hlen]
  omega

open ENNReal in
/-- (d) Shoup's bound, exact form: for a uniform secret `x ∈ ZMod p`, a generic algorithm making
`q` queries outputs `x` with probability at most `((q + 2).choose 2 + 1) / p`. -/
theorem prob_dlog_success_le (A : GenericAlg p) (q : ℕ) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | output A x q = x} ≤
      (((q + 2).choose 2 + 1 : ℕ) : ℝ≥0∞) / p := by
  classical
  have hs : {x | output A x q = x} =
      ((univ.filter (fun x : ZMod p => output A x q = x) : Finset (ZMod p)) : Set (ZMod p)) := by
    ext x; simp
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, ZMod.card]
  gcongr
  exact_mod_cast card_dlog_success_le A q

/-- (d) Shoup's bound: `Pr[A outputs x] ≤ (q + 2)² / (2 p)` for a uniform secret `x`. -/
theorem prob_dlog_success_le_sq (A : GenericAlg p) (q : ℕ) :
    ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | output A x q = x}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := prob_dlog_success_le A q
  have hfin : ((((q + 2).choose 2 + 1 : ℕ)) : ENNReal) / p ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin h1) hfin).mpr h1
  refine h2.trans ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hc : ((q + 2).choose 2 : ℝ) * 2 = ((q : ℝ) + 2) * ((q : ℝ) + 1) := by
    have := two_mul_choose_two q
    have : ((2 * (q + 2).choose 2 : ℕ) : ℝ) = (((q + 2) * (q + 1) : ℕ) : ℝ) := by rw [this]
    push_cast at this
    linarith
  rw [div_le_div_iff₀ hp (by positivity)]
  push_cast
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

end Shoup

end EllipticCurve_y2_x3_x2_12.A2Follow
