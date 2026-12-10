/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.ShoupGGM
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Shoup's generic-group bound for randomized adaptive algorithms (PMF monad)

This file extends `ShoupGGM.lean` (deterministic algorithms) to **randomized, adaptive**
generic algorithms, with all randomness expressed in Mathlib's `PMF` monad. For a prime `p`:

* (e) `prob_collision_pmf_le`, `prob_collision_pmf_le_sq`: if a finite set `T` of linear forms
  `aX + b` over `ZMod p` is drawn from **any** distribution `μ` supported on sets of at most
  `q + 2` forms, and the secret `x` is uniform and independent of `T`, then
  `Pr[two distinct members of T agree at x] ≤ (q + 2).choose 2 / p ≤ (q + 2)² / (2 p)`.
  Transcripts are tracked as a `Finset` (duplicate queries merge), so no padding is needed and
  the bound holds for every prime `p`, including `p ≤ q + 2`.
* (f) the real and the ideal game of a randomized adaptive algorithm in Maurer's handle model
  (`realGame`, `idealGame`), run step by step in the `PMF` monad (`play`): in the real game the
  oracle table holds the group elements `1, x, …` of `ZMod p`; in the ideal game it holds the
  formal linear forms, so the whole run is independent of `x`. `play_eq_of_good` proves that the
  two runs assign the **same probability to every history** whose simulated table has no
  collision at `x` (an induction over the `q` steps); from it,
  `real_ideal_dist_le_bad`: for every event `E`, `|Pr_real[E] − Pr_ideal[E]| ≤ Pr_ideal[Bad]`,
  and `real_ideal_advantage_le`: `|Pr_real[E] − Pr_ideal[E]| ≤ (q + 2)² / (2 p)`.
* (h) `sqrt_le_of_rand_dlog_success_ge`, `le_queries_of_rand_dlog_success_ge`: the square-root
  barrier, `√(2 p ε) ≤ q + 2`, so success probability `ε` needs `Ω(√p)` queries.
* (g) `prob_rand_dlog_success_le`, `prob_rand_dlog_success_le_sq`: a randomized generic
  algorithm making `q` queries outputs the uniform secret with probability at most
  `((q + 2).choose 2 + 1) / p ≤ (q + 2)² / (2 p)`.

## The model (f)

A randomized generic algorithm with moves in a type `M` has a kernel `step` that, from its own
past moves (newest first) and all oracle replies so far, gives a distribution over its next move;
`query m = (i, j, a, b)` is the query a move makes (the oracle appends `a · Tᵢ + b · Tⱼ`, an
out-of-range handle reads `0`), and `guess` gives a distribution over the final output from the
full history. Since moves may carry arbitrary data, the algorithm may keep any internal random
state in its moves. As in `ShoupGGM.lean`, the oracle reveals the **equality pattern** of the
table (which earlier entries equal the new one); that is all that Shoup's random injective
labels reveal. Random labels in `Fin N` themselves are not modelled.

## Scope (what this is NOT)

The bound limits **generic** algorithms only. It does not prove (A2), does not prove that any
concrete discrete-logarithm problem (in particular on `y² = x³ + x² − 12`) is hard, and says
nothing about P versus NP.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

namespace Shoup

open Finset
open scoped ENNReal

/-! ### PMF helpers -/

/-- The probability of `s` under `P.bind (pure ∘ f)` is that of `f ⁻¹' s` under `P`. -/
theorem toOuterMeasure_bind_pure_apply {α β : Type*} (P : PMF α) (f : α → β) (s : Set β) :
    (P.bind fun a => PMF.pure (f a)).toOuterMeasure s = P.toOuterMeasure (f ⁻¹' s) :=
  PMF.toOuterMeasure_map_apply f P s

/-- A probability mass function gives total mass one to a set and its complement. -/
theorem toOuterMeasure_add_compl {α : Type*} (P : PMF α) (G : Set α) :
    P.toOuterMeasure G + P.toOuterMeasure Gᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  simp only [Set.indicator_self_add_compl_apply]
  exact P.tsum_coe

theorem toOuterMeasure_ne_top {α : Type*} (P : PMF α) (s : Set α) : P.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((toOuterMeasure_add_compl P s) ▸ le_self_add)

/-- Two distributions that agree pointwise on a set `G` give the same mass to `E ∩ G` and to
`Gᶜ`; hence `P E ≤ P' (E ∩ G) + P' Gᶜ` (the "identical until bad" principle). -/
theorem toOuterMeasure_le_of_agree {α : Type*} (P P' : PMF α) (G : Set α)
    (hag : ∀ a ∈ G, P a = P' a) (E : Set α) :
    P.toOuterMeasure E ≤ P'.toOuterMeasure (E ∩ G) + P'.toOuterMeasure Gᶜ := by
  have hsub : ∀ S ⊆ G, P.toOuterMeasure S = P'.toOuterMeasure S := by
    intro S hS
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, hag a (hS ha)]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  have hG := hsub G le_rfl
  have hc : P.toOuterMeasure Gᶜ = P'.toOuterMeasure Gᶜ := by
    have h1 := toOuterMeasure_add_compl P G
    have h2 := toOuterMeasure_add_compl P' G
    rw [hG] at h1
    exact (ENNReal.add_right_inj (toOuterMeasure_ne_top P' G)).mp (h1.trans h2.symm)
  calc P.toOuterMeasure E ≤ P.toOuterMeasure ((E ∩ G) ∪ Gᶜ) := by
        refine MeasureTheory.measure_mono fun a ha => ?_
        by_cases hg : a ∈ G
        · exact Or.inl ⟨ha, hg⟩
        · exact Or.inr hg
    _ ≤ P.toOuterMeasure (E ∩ G) + P.toOuterMeasure Gᶜ := MeasureTheory.measure_union_le _ _
    _ = P'.toOuterMeasure (E ∩ G) + P'.toOuterMeasure Gᶜ := by
        rw [hsub _ Set.inter_subset_right, hc]

/-- Draw `ω` from `μ`, then an independent uniform secret `x ∈ ZMod p`. -/
noncomputable def withSecret {p : ℕ} [NeZero p] {Ω : Type*} (μ : PMF Ω) : PMF (Ω × ZMod p) :=
  μ.bind fun ω => (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure (ω, x)

theorem withSecret_apply_set {p : ℕ} [NeZero p] {Ω : Type*} (μ : PMF Ω) (s : Set (Ω × ZMod p)) :
    (withSecret μ).toOuterMeasure s =
      ∑' ω, μ ω * (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | (ω, x) ∈ s} := by
  rw [withSecret, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun ω => ?_
  rw [toOuterMeasure_bind_pure_apply]
  rfl

/-- Averaging: if every `ω` in the support of `μ` has conditional probability at most `c`, so
does the joint probability. -/
theorem withSecret_le_of_forall {p : ℕ} [NeZero p] {Ω : Type*} (μ : PMF Ω)
    (s : Set (Ω × ZMod p)) (c : ℝ≥0∞)
    (h : ∀ ω, μ ω ≠ 0 → (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {x | (ω, x) ∈ s} ≤ c) :
    (withSecret μ).toOuterMeasure s ≤ c := by
  rw [withSecret_apply_set]
  calc _ ≤ ∑' ω, μ ω * c := by
        refine ENNReal.tsum_le_tsum fun ω => ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · exact mul_le_mul_left' (h ω h0) _
    _ = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

variable {p : ℕ} [Fact p.Prime]

/-- Real form of a bound `≤ ((q + 2).choose 2 + 1) / p`: it is at most `(q + 2)² / (2 p)`. -/
theorem toReal_le_sq_of_le (q : ℕ) {a : ℝ≥0∞}
    (h : a ≤ (((q + 2).choose 2 + 1 : ℕ) : ℝ≥0∞) / p) :
    a.toReal ≤ ((q : ℝ) + 2) ^ 2 / (2 * p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hfin : ((((q + 2).choose 2 + 1 : ℕ)) : ENNReal) / p ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin h) hfin).mpr h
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

omit [Fact p.Prime] in
theorem choose_div_le_succ (q : ℕ) :
    (((q + 2).choose 2 : ℕ) : ℝ≥0∞) / p ≤ (((q + 2).choose 2 + 1 : ℕ) : ℝ≥0∞) / p := by
  gcongr
  exact_mod_cast Nat.le_succ _

/-! ### (e) Collisions in a finite set of forms, for any independent distribution -/

open Classical in
/-- Secrets at which two distinct members of the finite set `S` of forms agree. -/
noncomputable def finsetCollisionSecrets (S : Finset (ZMod p × ZMod p)) : Finset (ZMod p) :=
  univ.filter (fun x => ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ev x u = ev x w)

/-- At most `S.card.choose 2` secrets make two distinct members of `S` agree. -/
theorem card_finsetCollisionSecrets_le (S : Finset (ZMod p × ZMod p)) :
    (finsetCollisionSecrets S).card ≤ S.card.choose 2 := by
  classical
  let e := S.equivFin
  let L : Fin S.card → ZMod p × ZMod p := fun i => (e.symm i).1
  refine le_trans (card_le_card ?_) (card_collisionSecrets_le L)
  intro x hx
  simp only [finsetCollisionSecrets, mem_filter, mem_univ, true_and] at hx
  obtain ⟨u, hu, w, hw, hne, he⟩ := hx
  simp only [collisionSecrets, mem_filter, mem_univ, true_and]
  have hLu : L (e ⟨u, hu⟩) = u := by simp [L]
  have hLw : L (e ⟨w, hw⟩) = w := by simp [L]
  rcases lt_trichotomy (e ⟨u, hu⟩) (e ⟨w, hw⟩) with h | h | h
  · exact ⟨_, _, h, by rw [hLu, hLw]; exact hne, by rw [hLu, hLw]; exact he⟩
  · exfalso
    apply hne
    have := congrArg Subtype.val (e.injective h)
    simpa using this
  · exact ⟨_, _, h, by rw [hLu, hLw]; exact fun h' => hne h'.symm,
      by rw [hLu, hLw]; exact he.symm⟩

/-- For a uniform secret: `Pr[two distinct members of S agree] ≤ S.card.choose 2 / p`. -/
theorem prob_finsetCollision_le (S : Finset (ZMod p × ZMod p)) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {x | ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ev x u = ev x w} ≤ (S.card.choose 2 : ℝ≥0∞) / p := by
  classical
  have hs : {x | ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ev x u = ev x w} =
      ((finsetCollisionSecrets S : Finset (ZMod p)) : Set (ZMod p)) := by
    ext x; simp [finsetCollisionSecrets]
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, ZMod.card]
  gcongr
  exact_mod_cast card_finsetCollisionSecrets_le S

/-- (e), general form: `ω` drawn from any `μ`, a transcript `S ω` of at most `q + 2` forms on the
support of `μ`, and an independent uniform secret. -/
theorem prob_collision_pmf_le_of_support {Ω : Type*} (μ : PMF Ω)
    (S : Ω → Finset (ZMod p × ZMod p)) (q : ℕ) (hS : ∀ ω, μ ω ≠ 0 → (S ω).card ≤ q + 2) :
    (withSecret μ).toOuterMeasure
        {z : Ω × ZMod p | ∃ u ∈ S z.1, ∃ w ∈ S z.1, u ≠ w ∧ ev z.2 u = ev z.2 w} ≤
      (((q + 2).choose 2 : ℕ) : ℝ≥0∞) / p := by
  refine withSecret_le_of_forall μ _ _ fun ω hω => (prob_finsetCollision_le (S ω)).trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_choose 2 (hS ω hω)

/-- (e) For any distribution `μ` on finite sets of at most `q + 2` linear forms and an
independent uniform secret `x`: `Pr[two distinct members of T agree at x] ≤ (q+2).choose 2 / p`. -/
theorem prob_collision_pmf_le (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ)
    (hμ : ∀ T ∈ μ.support, T.card ≤ q + 2) :
    ((withSecret μ).toOuterMeasure
        {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ ev z.2 u = ev z.2 w}).toReal ≤
      ((q + 2).choose 2 : ℝ) / p := by
  have h := prob_collision_pmf_le_of_support μ id q (fun T hT => hμ T hT)
  have hfin : (((q + 2).choose 2 : ℕ) : ℝ≥0∞) / p ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin h) hfin).mpr h
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2
  exact h2

/-- (e) The same probability is at most `(q + 2)² / (2 p)`. -/
theorem prob_collision_pmf_le_sq (μ : PMF (Finset (ZMod p × ZMod p))) (q : ℕ)
    (hμ : ∀ T ∈ μ.support, T.card ≤ q + 2) :
    ((withSecret μ).toOuterMeasure
        {z | ∃ u ∈ z.1, ∃ w ∈ z.1, u ≠ w ∧ ev z.2 u = ev z.2 w}).toReal ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p) :=
  toReal_le_sq_of_le q ((prob_collision_pmf_le_of_support μ id q
    (fun T hT => hμ T hT)).trans (choose_div_le_succ q))

/-! ### (f) Randomized adaptive algorithms: real and ideal games -/

/-- A randomized adaptive generic algorithm with moves in `M`. -/
structure RandGenericAlg (p : ℕ) (M : Type) where
  /-- distribution of the next move, from the past moves (newest first) and the replies so far -/
  step : List M → List (List Bool) → PMF M
  /-- the query `(i, j, a, b)` made by a move: append `a · Tᵢ + b · Tⱼ` -/
  query : M → ℕ × ℕ × ZMod p × ZMod p
  /-- distribution of the final guess, from all moves and all replies -/
  guess : List M → List (List Bool) → PMF (ZMod p)

/-- Table and replies after the moves `ms` (newest first), on an abstract table with entries in
`α`: `comb a b u v` is the new entry, `d` the value at an out-of-range handle, `g` and `h` the
two initial entries. -/
def tab {M α : Type*} [DecidableEq α] (query : M → ℕ × ℕ × ZMod p × ZMod p)
    (comb : ZMod p → ZMod p → α → α → α) (d g h : α) : List M → List α × List (List Bool)
  | [] => push (push ([], []) g) h
  | m :: ms =>
    push (tab query comb d g h ms)
      (comb (query m).2.2.1 (query m).2.2.2
        ((tab query comb d g h ms).1.getD (query m).1 d)
        ((tab query comb d g h ms).1.getD (query m).2.1 d))

/-- The real table on secret `x`: group elements `1, x, …` of `ZMod p`. -/
def realTab {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (ms : List M) :
    List (ZMod p) × List (List Bool) :=
  tab A.query (fun a b u v => a * u + b * v) 0 1 x ms

/-- The simulated table: linear forms (`(0, 1)` is `1`, `(1, 0)` is `X`), independent of `x`. -/
def simTab {M : Type} (A : RandGenericAlg p M) (ms : List M) :
    List (ZMod p × ZMod p) × List (List Bool) :=
  tab A.query (fun a b u v => (a * u.1 + b * v.1, a * u.2 + b * v.2)) (0, 0) (0, 1) (1, 0) ms

/-- The run for `k` steps in the `PMF` monad, when the algorithm sees the replies `view ms`:
distribution of the move history (newest first). -/
noncomputable def play {M : Type} (A : RandGenericAlg p M) (view : List M → List (List Bool)) :
    ℕ → PMF (List M)
  | 0 => PMF.pure []
  | k + 1 => (play A view k).bind fun ms =>
      (A.step ms (view ms)).bind fun m => PMF.pure (m :: ms)

/-- Distribution of (move history, final guess) after `k` steps. -/
noncomputable def outcome {M : Type} (A : RandGenericAlg p M)
    (view : List M → List (List Bool)) (k : ℕ) : PMF (List M × ZMod p) :=
  (play A view k).bind fun ms => (A.guess ms (view ms)).bind fun g => PMF.pure (ms, g)

/-- The real game with `q` queries: uniform secret `x`, then the algorithm against the oracle on
`1, x`. Returns ((history, guess), x). -/
noncomputable def realGame {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    PMF ((List M × ZMod p) × ZMod p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (outcome A (fun ms => (realTab A x ms).2) q).bind fun o => PMF.pure (o, x)

/-- The ideal game: the algorithm against the symbolic simulator (independent of `x`), and an
independent uniform secret. -/
noncomputable def idealGame {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    PMF ((List M × ZMod p) × ZMod p) :=
  withSecret (outcome A (fun ms => (simTab A ms).2) q)

/-- The bad event: two distinct forms of the simulated table agree at the secret. -/
def Bad {M : Type} (A : RandGenericAlg p M) : Set ((List M × ZMod p) × ZMod p) :=
  {z | ∃ u ∈ (simTab A z.1.1).1, ∃ w ∈ (simTab A z.1.1).1, u ≠ w ∧ ev z.2 u = ev z.2 w}

/-- No collision at `x` in the simulated table of `ms`. -/
def Good {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (ms : List M) : Prop :=
  ∀ u ∈ (simTab A ms).1, ∀ w ∈ (simTab A ms).1, ev x u = ev x w → u = w

omit [Fact p.Prime] in
theorem tab_length {M α : Type*} [DecidableEq α] (query : M → ℕ × ℕ × ZMod p × ZMod p)
    (comb : ZMod p → ZMod p → α → α → α) (d g h : α) (ms : List M) :
    (tab query comb d g h ms).1.length = ms.length + 2 := by
  induction ms with
  | nil => simp [tab, push]
  | cons m ms ih => simp [tab, push, ih]

omit [Fact p.Prime] in
theorem tab_mono {M α : Type*} [DecidableEq α] (query : M → ℕ × ℕ × ZMod p × ZMod p)
    (comb : ZMod p → ZMod p → α → α → α) (d g h : α) (m : M) (ms : List M) {u : α}
    (hu : u ∈ (tab query comb d g h ms).1) : u ∈ (tab query comb d g h (m :: ms)).1 := by
  simp only [tab, push, List.mem_append]
  exact Or.inl hu

omit [Fact p.Prime] in
/-- Simulation lemma for `tab` (as `run_map` for deterministic algorithms). -/
theorem tab_map {M α β : Type*} [DecidableEq α] [DecidableEq β]
    (query : M → ℕ × ℕ × ZMod p × ZMod p)
    (combα : ZMod p → ZMod p → α → α → α) (dα gα hα : α)
    (combβ : ZMod p → ZMod p → β → β → β) (dβ gβ hβ : β) (φ : β → α)
    (hcomb : ∀ a b u v, φ (combβ a b u v) = combα a b (φ u) (φ v))
    (hd : φ dβ = dα) (hg : φ gβ = gα) (hh : φ hβ = hα) (ms : List M)
    (hinj : ∀ u ∈ (tab query combβ dβ gβ hβ ms).1, ∀ w ∈ (tab query combβ dβ gβ hβ ms).1,
      φ u = φ w → u = w) :
    tab query combα dα gα hα ms =
      ((tab query combβ dβ gβ hβ ms).1.map φ, (tab query combβ dβ gβ hβ ms).2) := by
  induction ms with
  | nil =>
    have h0 : (([] : List α), ([] : List (List Bool))) = (([] : List β).map φ, []) := rfl
    have hinj1 : ∀ u ∈ (push ([], []) gβ).1, ∀ w ∈ (push ([], []) gβ).1, φ u = φ w → u = w := by
      intro u hu w hw
      exact hinj u (by simp [tab, push] at hu ⊢; simp [hu]) w
        (by simp [tab, push] at hw ⊢; simp [hw])
    show push (push ([], []) gα) hα = _
    rw [← hg, ← hh, h0, push_map φ _ _ hinj1, push_map φ _ _ hinj]
    rfl
  | cons m ms ih =>
    have hinjk : ∀ u ∈ (tab query combβ dβ gβ hβ ms).1, ∀ w ∈ (tab query combβ dβ gβ hβ ms).1,
        φ u = φ w → u = w := fun u hu w hw => hinj u (tab_mono query _ _ _ _ m ms hu) w
          (tab_mono query _ _ _ _ m ms hw)
    have e := ih hinjk
    show push (tab query combα dα gα hα ms) _ = _
    rw [e]
    simp only
    rw [← hd, List.getD_map, List.getD_map, ← hcomb]
    exact push_map φ _ _ hinj

/-- Without a collision, the real table is the evaluation of the simulated one, with the same
replies. -/
theorem realTab_eq_of_good {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (ms : List M)
    (hx : Good A x ms) :
    realTab A x ms = ((simTab A ms).1.map (ev x), (simTab A ms).2) := by
  refine tab_map A.query _ 0 1 x _ (0, 0) (0, 1) (1, 0) (ev x) ?_ ?_ ?_ ?_ ms hx
  · intro a b u v; simp only [ev]; ring
  · simp [ev]
  · simp [ev]
  · simp [ev]

theorem view_eq_of_good {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (ms : List M)
    (hx : Good A x ms) : (realTab A x ms).2 = (simTab A ms).2 := by
  rw [realTab_eq_of_good A x ms hx]

theorem good_tail {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (m : M) (ms : List M)
    (hx : Good A x (m :: ms)) : Good A x ms := fun u hu w hw =>
  hx u (tab_mono A.query _ _ _ _ m ms hu) w (tab_mono A.query _ _ _ _ m ms hw)

omit [Fact p.Prime] in
theorem bind_pure_cons_apply_eq_zero {M : Type} (D : PMF M) (ms ms' : List M)
    (hne : ∀ m, ms' ≠ m :: ms) : (D.bind fun m => PMF.pure (m :: ms)) ms' = 0 := by
  rw [PMF.bind_apply]
  exact ENNReal.tsum_eq_zero.mpr fun m => by rw [PMF.pure_apply, if_neg (hne m), mul_zero]

omit [Fact p.Prime] in
theorem bind_pure_pair_apply_eq_zero {α β : Type*} (D : PMF β) (a : α) (o : α × β)
    (hne : o.1 ≠ a) : (D.bind fun g => PMF.pure (a, g)) o = 0 := by
  rw [PMF.bind_apply]
  exact ENNReal.tsum_eq_zero.mpr fun g => by
    rw [PMF.pure_apply, if_neg (fun e => hne (by rw [e])), mul_zero]

/-- **Identical until bad, step by step.** The real and the ideal run assign the same
probability to every history whose simulated table has no collision at `x`. Proved by induction
over the steps: along such a history every prefix is collision-free, so the algorithm sees the
same replies in both runs and draws each move with the same probability. -/
theorem play_eq_of_good {M : Type} (A : RandGenericAlg p M) (x : ZMod p) :
    ∀ (k : ℕ) (ms : List M), Good A x ms →
      play A (fun ms => (realTab A x ms).2) k ms = play A (fun ms => (simTab A ms).2) k ms := by
  intro k
  induction k with
  | zero => intro ms _; rfl
  | succ k ih =>
    intro ms hms
    rw [play, play, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ms0 => ?_
    cases ms with
    | nil =>
      rw [bind_pure_cons_apply_eq_zero _ _ _ (fun m => (List.cons_ne_nil m ms0).symm),
        bind_pure_cons_apply_eq_zero _ _ _ (fun m => (List.cons_ne_nil m ms0).symm), mul_zero, mul_zero]
    | cons m' t =>
      by_cases ht : t = ms0
      · subst ht
        have hg := good_tail A x m' t hms
        rw [ih t hg, view_eq_of_good A x t hg]
      · have hne : ∀ m, m' :: t ≠ m :: ms0 := fun m e => ht (List.cons.inj e).2
        rw [bind_pure_cons_apply_eq_zero _ _ _ hne, bind_pure_cons_apply_eq_zero _ _ _ hne, mul_zero,
          mul_zero]

/-- The same for (history, guess). -/
theorem outcome_eq_of_good {M : Type} (A : RandGenericAlg p M) (x : ZMod p) (k : ℕ)
    (o : List M × ZMod p) (ho : Good A x o.1) :
    outcome A (fun ms => (realTab A x ms).2) k o = outcome A (fun ms => (simTab A ms).2) k o := by
  rw [outcome, outcome, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun ms => ?_
  by_cases hm : o.1 = ms
  · subst hm
    rw [play_eq_of_good A x k o.1 ho, view_eq_of_good A x o.1 ho]
  · rw [bind_pure_pair_apply_eq_zero _ ms o hm, bind_pure_pair_apply_eq_zero _ ms o hm, mul_zero,
      mul_zero]

omit [Fact p.Prime] in
theorem play_length {M : Type} (A : RandGenericAlg p M) (view : List M → List (List Bool)) :
    ∀ (k : ℕ) (ms : List M), play A view k ms ≠ 0 → ms.length = k := by
  intro k
  induction k with
  | zero =>
    intro ms h
    simp only [play, PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    rw [h.1]; rfl
  | succ k ih =>
    intro ms h
    have h' : ms ∈ (play A view (k + 1)).support := h
    simp only [play, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h'
    obtain ⟨ms0, h0, m, _, rfl⟩ := h'
    simp [ih ms0 h0]

omit [Fact p.Prime] in
theorem outcome_length {M : Type} (A : RandGenericAlg p M) (view : List M → List (List Bool))
    (k : ℕ) (o : List M × ZMod p) (h : outcome A view k o ≠ 0) : o.1.length = k := by
  have h' : o ∈ (outcome A view k).support := h
  simp only [outcome, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h'
  obtain ⟨ms, hms, g, _, rfl⟩ := h'
  exact play_length A view k ms hms

/-- The ideal game, written secret-first. -/
theorem idealGame_eq {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    idealGame A q = (PMF.uniformOfFintype (ZMod p)).bind fun x =>
      (outcome A (fun ms => (simTab A ms).2) q).bind fun o => PMF.pure (o, x) :=
  PMF.bind_comm _ _ _

/-- **Real vs ideal, one-sided**: `Pr_real[E] ≤ Pr_ideal[E] + Pr_ideal[Bad]`, and symmetrically. -/
theorem realGame_le_idealGame_add {M : Type} (A : RandGenericAlg p M) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)) :
    (realGame A q).toOuterMeasure E ≤
        (idealGame A q).toOuterMeasure E + (idealGame A q).toOuterMeasure (Bad A) ∧
      (idealGame A q).toOuterMeasure E ≤
        (realGame A q).toOuterMeasure E + (idealGame A q).toOuterMeasure (Bad A) := by
  set U := PMF.uniformOfFintype (ZMod p)
  set R := fun x : ZMod p => outcome A (fun ms => (realTab A x ms).2) q
  set I := outcome A (fun ms => (simTab A ms).2) q
  have hR : realGame A q = U.bind fun x => (R x).bind fun o => PMF.pure (o, x) := rfl
  have hI := idealGame_eq A q
  have sec : ∀ (P : ZMod p → PMF (List M × ZMod p)) (s : Set ((List M × ZMod p) × ZMod p)),
      (U.bind fun x => (P x).bind fun o => PMF.pure (o, x)).toOuterMeasure s =
        ∑' x, U x * (P x).toOuterMeasure {o | (o, x) ∈ s} := by
    intro P s
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun x => ?_
    rw [toOuterMeasure_bind_pure_apply]
    rfl
  have hag : ∀ x, ∀ o ∈ {o : List M × ZMod p | Good A x o.1}, R x o = I o :=
    fun x o ho => outcome_eq_of_good A x q o ho
  have hag' : ∀ x, ∀ o ∈ {o : List M × ZMod p | Good A x o.1}, I o = R x o :=
    fun x o ho => (hag x o ho).symm
  have hbad : ∀ x, {o : List M × ZMod p | Good A x o.1}ᶜ = {o | (o, x) ∈ Bad A} := by
    intro x; ext o
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Good, Bad, not_forall]
    constructor
    · rintro ⟨u, hu, w, hw, he, hne⟩; exact ⟨u, hu, w, hw, hne, he⟩
    · rintro ⟨u, hu, w, hw, hne, he⟩; exact ⟨u, hu, w, hw, he, hne⟩
  have hcomp : ∀ x, (R x).toOuterMeasure {o | Good A x o.1}ᶜ =
      I.toOuterMeasure {o | Good A x o.1}ᶜ := by
    intro x
    have h1 := toOuterMeasure_le_of_agree (R x) I _ (hag x) {o | Good A x o.1}ᶜ
    have h2 := toOuterMeasure_le_of_agree I (R x) _ (hag' x) {o | Good A x o.1}ᶜ
    simp only [Set.compl_inter_self, MeasureTheory.measure_empty, zero_add] at h1 h2
    exact le_antisymm h1 h2
  constructor
  · rw [hR, hI, sec, sec, sec, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← mul_add]
    refine mul_le_mul_left' ?_ _
    refine (toOuterMeasure_le_of_agree (R x) I _ (hag x) _).trans ?_
    rw [hbad x]
    gcongr
    exact Set.inter_subset_left
  · rw [hR, hI, sec, sec, sec, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← mul_add]
    refine mul_le_mul_left' ?_ _
    refine (toOuterMeasure_le_of_agree I (R x) _ (hag' x) _).trans ?_
    rw [hcomp x, hbad x]
    gcongr
    exact Set.inter_subset_left

/-- `Pr_ideal[Bad] ≤ (q + 2).choose 2 / p`: the simulated run is independent of the secret and
its table has `q + 2` entries. -/
theorem prob_bad_le {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    (idealGame A q).toOuterMeasure (Bad A) ≤ (((q + 2).choose 2 : ℕ) : ℝ≥0∞) / p := by
  classical
  have h := prob_collision_pmf_le_of_support (outcome A (fun ms => (simTab A ms).2) q)
    (fun o => (simTab A o.1).1.toFinset) q (fun o ho => by
      refine (List.toFinset_card_le _).trans (le_of_eq ?_)
      rw [simTab, tab_length, outcome_length A _ q o ho])
  refine le_of_eq_of_le ?_ h
  congr 1
  ext z
  simp [Bad]

/-- (f) **Real vs ideal**: for every event `E` on ((history, guess), secret),
`|Pr_real[E] − Pr_ideal[E]| ≤ Pr_ideal[Bad]`. -/
theorem real_ideal_dist_le_bad {M : Type} (A : RandGenericAlg p M) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)) :
    |((realGame A q).toOuterMeasure E).toReal - ((idealGame A q).toOuterMeasure E).toReal| ≤
      ((idealGame A q).toOuterMeasure (Bad A)).toReal := by
  obtain ⟨h1, h2⟩ := realGame_le_idealGame_add A q E
  have f1 := toOuterMeasure_ne_top (realGame A q) E
  have f2 := toOuterMeasure_ne_top (idealGame A q) E
  have f3 := toOuterMeasure_ne_top (idealGame A q) (Bad A)
  have g1 := (ENNReal.toReal_le_toReal f1 (ENNReal.add_ne_top.mpr ⟨f2, f3⟩)).mpr h1
  have g2 := (ENNReal.toReal_le_toReal f2 (ENNReal.add_ne_top.mpr ⟨f1, f3⟩)).mpr h2
  rw [ENNReal.toReal_add f2 f3] at g1
  rw [ENNReal.toReal_add f1 f3] at g2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- (f) **Shoup's distinguishing bound**: for every event `E`,
`|Pr_real[E] − Pr_ideal[E]| ≤ (q + 2)² / (2 p)`. -/
theorem real_ideal_advantage_le {M : Type} (A : RandGenericAlg p M) (q : ℕ)
    (E : Set ((List M × ZMod p) × ZMod p)) :
    |((realGame A q).toOuterMeasure E).toReal - ((idealGame A q).toOuterMeasure E).toReal| ≤
      ((q : ℝ) + 2) ^ 2 / (2 * p) :=
  (real_ideal_dist_le_bad A q E).trans
    (toReal_le_sq_of_le q ((prob_bad_le A q).trans (choose_div_le_succ q)))

/-! ### (g) Discrete-logarithm success of a randomized generic algorithm -/

/-- In the ideal game the guess is independent of the secret: `Pr[guess = x] ≤ 1 / p`. -/
theorem ideal_success_le {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    (idealGame A q).toOuterMeasure {z | z.1.2 = z.2} ≤ (1 : ℝ≥0∞) / p := by
  classical
  refine withSecret_le_of_forall _ _ _ fun o _ => ?_
  have hs : {x : ZMod p | (o, x) ∈ {z : (List M × ZMod p) × ZMod p | z.1.2 = z.2}} =
      (({o.2} : Finset (ZMod p)) : Set (ZMod p)) := by
    ext x; simp [eq_comm]
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp

/-- (g) Exact form: `Pr_real[guess = x] ≤ ((q + 2).choose 2 + 1) / p`. -/
theorem prob_rand_dlog_success_le {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    (realGame A q).toOuterMeasure {z | z.1.2 = z.2} ≤
      (((q + 2).choose 2 + 1 : ℕ) : ℝ≥0∞) / p := by
  refine ((realGame_le_idealGame_add A q _).1.trans
    (add_le_add (ideal_success_le A q) (prob_bad_le A q))).trans (le_of_eq ?_)
  rw [ENNReal.div_add_div_same, add_comm]
  push_cast
  rfl

/-- (g) Shoup's bound for randomized generic algorithms: `Pr_real[guess = x] ≤ (q + 2)² / (2 p)`. -/
theorem prob_rand_dlog_success_le_sq {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal ≤ ((q : ℝ) + 2) ^ 2 / (2 * p) :=
  toReal_le_sq_of_le q (prob_rand_dlog_success_le A q)

/-! ### (h) Square-root barrier -/

/-- (h) **Square-root barrier.** If a randomized generic algorithm making `q` queries recovers the
uniform secret with probability at least `ε ≥ 0`, then `√(2 p ε) ≤ q + 2`. -/
theorem sqrt_le_of_rand_dlog_success_ge {M : Type} (A : RandGenericAlg p M) (q : ℕ) (ε : ℝ)
    (hε : ε ≤ ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal) :
    Real.sqrt (2 * p * ε) ≤ (q : ℝ) + 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := hε.trans (prob_rand_dlog_success_le_sq A q)
  rw [le_div_iff₀ (by positivity)] at h
  calc Real.sqrt (2 * p * ε) = Real.sqrt (ε * (2 * p)) := by ring_nf
    _ ≤ Real.sqrt (((q : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = (q : ℝ) + 2 := Real.sqrt_sq (by positivity)

/-- (h) Equivalently, `√(2 p ε) − 2 ≤ q`. -/
theorem le_queries_of_rand_dlog_success_ge {M : Type} (A : RandGenericAlg p M) (q : ℕ) (ε : ℝ)
    (hε : ε ≤ ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal) :
    Real.sqrt (2 * p * ε) - 2 ≤ (q : ℝ) := by
  have := sqrt_le_of_rand_dlog_success_ge A q ε hε
  linarith

end Shoup

end EllipticCurve_y2_x3_x2_12.A2Follow
