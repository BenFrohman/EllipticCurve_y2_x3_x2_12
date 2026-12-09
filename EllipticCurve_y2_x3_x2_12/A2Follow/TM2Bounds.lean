/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.LiuPass.ZeroMachine
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Lattice.Fold

/-!
# TM2 stack growth, polynomial composition bound, and two non-vacuity smoke tests

Written against the pinned Mathlib (`Turing.TM2.Stmt Γ Λ σ` has seven constructors, no `move`;
configurations have fields `l`, `var`, `stk`; step counting is `EvalsToInTime`, an iterate of
`flip bind` on `Option`).

* `stmtMaxPushes`, `stepAux_length_le`, `finTM2MaxPushes`, `finTM2_step_length_le`,
  `finTM2_iterate_bind_length_le`, `finTM2_evalsToInTime_length_le`: a macro-step executes a whole
  statement and can push several times, so stack growth is bounded by `C * t` with `C` the maximum
  number of pushes over the (finite) set of labels, not by `t`.
* `composedTimePoly`, `poly_comp_eval_bound`: the arithmetic of the time bound of a composition.
  This is **arithmetic only**; the composed machine itself is *not* constructed here, so
  `PolyTimeComp` (see `TM2Hyp.lean`) is still a named hypothesis.
* `id_smoke_test_comp`: `id ∘ id` is `TM2ComputableInPolyTime`.
* `selfEqTM`/`selfEqComputer`: a real machine for `w ↦ decide (id w = w)`.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing

/-! ### Stack growth -/

/-- Maximum number of `push` instructions along any path of a statement. -/
def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s => 1 + stmtMaxPushes s
  | .peek _ _ s => stmtMaxPushes s
  | .pop _ _ s => stmtMaxPushes s
  | .load _ s => stmtMaxPushes s
  | .branch _ s₁ s₂ => max (stmtMaxPushes s₁) (stmtMaxPushes s₂)
  | .goto _ => 0
  | .halt => 0

/-- Executing a statement grows any stack by at most `stmtMaxPushes`. -/
lemma stepAux_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (stmt : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux stmt v S).stk k).length ≤ (S k).length + stmtMaxPushes stmt := by
  induction stmt generalizing v S with
  | push k' f s ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      refine le_trans (ih _ _) ?_
      by_cases hk : k' = k
      · subst hk
        simp <;> omega
      · simp [Function.update_of_ne (Ne.symm hk)] <;> omega
  | peek k' f s ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      exact ih _ S
  | pop k' f s ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      refine le_trans (ih _ _) ?_
      by_cases hk : k' = k
      · subst hk
        simp
      · simp [Function.update_of_ne (Ne.symm hk)]
  | load f s ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      exact ih _ S
  | branch f s₁ s₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases hb : f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

attribute [local instance] FinTM2.ΛFin

/-- The maximum number of pushes of one macro-step of `tm`. -/
def finTM2MaxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun q : tm.Λ => stmtMaxPushes (tm.m q))

lemma stmtMaxPushes_le_finTM2MaxPushes (tm : FinTM2) (q : tm.Λ) :
    stmtMaxPushes (tm.m q) ≤ finTM2MaxPushes tm :=
  Finset.le_sup (f := fun q : tm.Λ => stmtMaxPushes (tm.m q)) (Finset.mem_univ q)

/-- One macro-step grows any stack by at most `finTM2MaxPushes tm`. -/
lemma finTM2_step_length_le (tm : FinTM2) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hstep : TM2.step tm.m cfg = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + finTM2MaxPushes tm := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => simp [TM2.step] at hstep
  | some q =>
      simp only [TM2.step, Option.some.injEq] at hstep
      subst hstep
      have h1 := stepAux_length_le (tm.m q) v S k
      have h2 := stmtMaxPushes_le_finTM2MaxPushes tm q
      show _ ≤ (S k).length + _
      omega

lemma iterate_none (tm : FinTM2) (m : ℕ) :
    (flip bind tm.step)^[m] (none : Option tm.Cfg) = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

/-- Multi-step growth, over the iterate form used by `EvalsToInTime`. -/
theorem finTM2_iterate_bind_length_le (tm : FinTM2) (t : ℕ) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hrun : (flip bind tm.step)^[t] (some cfg) = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + finTM2MaxPushes tm * t := by
  induction t generalizing cfg with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hrun
      subst hrun
      simp
  | succ t ih =>
      rw [Function.iterate_succ_apply] at hrun
      have e : (flip bind tm.step) (some cfg) = tm.step cfg := rfl
      rw [e] at hrun
      cases hs : tm.step cfg with
      | none =>
          rw [hs, iterate_none] at hrun
          cases hrun
      | some cfg_mid =>
          rw [hs] at hrun
          have h1 := finTM2_step_length_le tm cfg cfg_mid hs k
          have h2 := ih cfg_mid hrun
          have h3 : finTM2MaxPushes tm * (t + 1) = finTM2MaxPushes tm * t + finTM2MaxPushes tm := by
            ring
          omega

/-- Output-length bound from an `EvalsToInTime` witness. -/
theorem finTM2_evalsToInTime_length_le (tm : FinTM2) (t : ℕ) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (heval : EvalsToInTime tm.step cfg (some cfg') t) (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + finTM2MaxPushes tm * t := by
  obtain ⟨⟨m, hrun⟩, hm_le⟩ := heval
  have h_bound := finTM2_iterate_bind_length_le tm m cfg cfg' hrun k
  have h_mul : finTM2MaxPushes tm * m ≤ finTM2MaxPushes tm * t :=
    Nat.mul_le_mul_left _ hm_le
  omega

/-! ### Polynomial arithmetic of a composition -/

/-- `X + C * P_F`: bound on the length of an intermediate output. -/
noncomputable def outputBoundPoly (tm : FinTM2) (P_F : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (finTM2MaxPushes tm) * P_F

/-- `P_F + (2 Q_F + 2) + P_G ∘ Q_F`. -/
noncomputable def composedTimePoly (tm : FinTM2) (P_F P_G : Polynomial ℕ) : Polynomial ℕ :=
  P_F + (Polynomial.C 2 * outputBoundPoly tm P_F + Polynomial.C 2) +
    P_G.comp (outputBoundPoly tm P_F)

lemma nat_poly_eval_mono (P : Polynomial ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    P.eval m₁ ≤ P.eval m₂ := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left (P.coeff i) (Nat.pow_le_pow_left hm i)

/-- The step arithmetic of a composition (arithmetic only: no composed machine is built). -/
theorem poly_comp_eval_bound (tm : FinTM2) (P_F P_G : Polynomial ℕ)
    (n t_F m t_copy t_G : ℕ)
    (htF : t_F ≤ P_F.eval n)
    (hm : m ≤ n + finTM2MaxPushes tm * t_F)
    (htCopy : t_copy ≤ 2 * m + 2)
    (htG : t_G ≤ P_G.eval m) :
    t_F + t_copy + t_G ≤ (composedTimePoly tm P_F P_G).eval n := by
  have hmul : finTM2MaxPushes tm * t_F ≤ finTM2MaxPushes tm * P_F.eval n :=
    Nat.mul_le_mul_left _ htF
  have hQ : (outputBoundPoly tm P_F).eval n = n + finTM2MaxPushes tm * P_F.eval n := by
    simp [outputBoundPoly]
  have hm_Q : m ≤ (outputBoundPoly tm P_F).eval n := by
    rw [hQ]; omega
  have htG_poly : t_G ≤ (P_G.comp (outputBoundPoly tm P_F)).eval n := by
    rw [Polynomial.eval_comp]
    exact le_trans htG (nat_poly_eval_mono P_G hm_Q)
  have hfin : (composedTimePoly tm P_F P_G).eval n =
      P_F.eval n + (2 * (outputBoundPoly tm P_F).eval n + 2) +
        (P_G.comp (outputBoundPoly tm P_F)).eval n := by
    simp only [composedTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hfin]
  omega

/-! ### Smoke tests -/

/-- `id ∘ id` is polynomial-time computable (non-vacuity of `PolyTimeComp`'s conclusion shape). -/
theorem id_smoke_test_comp :
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool
      (id ∘ id : List Bool → List Bool)) :=
  ⟨idComputableInPolyTime LiuPass.finEncodingListBool⟩

/-- One stack of bits: pop until empty, then push `true` and halt. -/
def selfEqTM : FinTM2 where
  K := Unit
  kDecidableEq := fun a b => isTrue (Subsingleton.elim a b)
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := TM2.Stmt.pop () (fun _ o => o.isSome)
    (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => ())
      (TM2.Stmt.push () (fun _ => true) TM2.Stmt.halt))

/-- Configurations of `selfEqTM`. -/
abbrev SCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool

theorem selfEqTM_step_cons (b : Bool) (s : List Bool) (v : Bool) :
    (flip bind selfEqTM.step) (some (TM2.Cfg.mk (some ()) v (fun _ => b :: s) : SCfg)) =
      some (TM2.Cfg.mk (some ()) true (fun _ => s) : SCfg) := rfl

theorem selfEqTM_iter (s : List Bool) (v : Bool) :
    (flip bind selfEqTM.step)^[s.length + 1] (some (TM2.Cfg.mk (some ()) v (fun _ => s) : SCfg)) =
      some (TM2.Cfg.mk none false (fun _ => [true]) : SCfg) := by
  induction s generalizing v with
  | nil => rfl
  | cons b s ih =>
    show (flip bind selfEqTM.step)^[s.length + 1]
        ((flip bind selfEqTM.step) (some (TM2.Cfg.mk (some ()) v (fun _ => b :: s) : SCfg))) = _
    rw [selfEqTM_step_cons]
    exact ih true

theorem selfEqTM_initList (l : List Bool) :
    initList selfEqTM l = (TM2.Cfg.mk (some ()) false (fun _ => l) : SCfg) := rfl

theorem selfEqTM_haltList :
    haltList selfEqTM [true] = (TM2.Cfg.mk none false (fun _ => [true]) : SCfg) := rfl

theorem selfEqTM_run (l : List Bool) :
    (flip bind selfEqTM.step)^[l.length + 1] (some (initList selfEqTM l)) =
      some (haltList selfEqTM [true]) := by
  rw [selfEqTM_initList, selfEqTM_haltList]
  exact selfEqTM_iter l false

/-- `selfEqTM` computes `w ↦ decide (id w = w)` (always `true`) in time `|w| + 1`. -/
noncomputable def selfEqComputer :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun w : List Bool => decide (id w = w)) where
  tm := selfEqTM
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := Polynomial.X + 1
  outputsFun a := by
    have h : decide (id a = a) = true := by simp
    simp only [h]
    unfold TM2OutputsInTime
    exact ⟨⟨_, selfEqTM_run _⟩, by simp⟩

theorem id_smoke_test_self_eq :
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun w : List Bool => decide (id w = w))) :=
  ⟨selfEqComputer⟩

end EllipticCurve_y2_x3_x2_12.A2Follow
