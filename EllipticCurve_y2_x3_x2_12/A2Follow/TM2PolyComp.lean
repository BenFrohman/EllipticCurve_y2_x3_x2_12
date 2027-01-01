/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import EllipticCurve_y2_x3_x2_12.A2Follow.TM2Bounds
import EllipticCurve_y2_x3_x2_12.A2Follow.TM2Hyp

/-!
# Composition of polynomial-time \`FinTM2\` machines (\`TM2ComputableInPolyTime.comp\`)

Milestone 1 toward discharging the named hypothesis \`Hyp_NP_witness_finder\`
(see \`docs/A2_BRIDGE_PLAN.md\`). In the pinned Mathlib (\`v4.22.0\`),
\`Mathlib/Computability/TMComputable.lean\` ends with
\`proof_wanted TM2ComputableInPolyTime.comp\`. This module proves exactly that statement as
\`tm2ComputableInPolyTime_comp\`.

Construction (as suggested by Mathlib's comment): the composed machine has one stack for every
stack of the first machine, one stack for every stack of the second, and one auxiliary stack.
It runs the first machine (its \`halt\` is replaced by a jump to the copy phase), copies and
retypes the first machine's output stack onto the second machine's input stack through the
auxiliary stack (two reversals, so the order is preserved), resets the state, runs the second
machine, and finally resets the state and halts. The copy program is written uniformly by
splitting on whether the intermediate alphabet is empty.

**Nothing here proves \`HardCurveGenerator\` (Conjecture A2) or \`PneNP\`; both remain open.**
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing Turing.TM2

/-! ### Generic toolkit -/

/-- A default stack family whose first stack holds a given list. -/
def stkWith {K : Type} [DecidableEq K] (Γ : K → Type) (k₀ : K) (L : List (Γ k₀)) :
    ∀ k, List (Γ k) :=
  fun k => @dite (List (Γ k)) (k = k₀) (‹DecidableEq K› k k₀) (fun h => by rw [h]; exact L)
    fun _ => []

lemma stkWith_same {K : Type} [DecidableEq K] (Γ : K → Type) (k₀ : K) (L : List (Γ k₀)) :
    stkWith Γ k₀ L k₀ = L := by
  simp [stkWith]

lemma stkWith_ne {K : Type} [DecidableEq K] (Γ : K → Type) (k₀ : K) (L : List (Γ k₀)) {k : K}
    (h : k ≠ k₀) : stkWith Γ k₀ L k = [] := by
  simp [stkWith, h]

/-- Chaining two runs of an iteration. -/
lemma iterate_chain {σ : Type*} (F : σ → σ) {m n : ℕ} {a b c : σ} (h₁ : F^[m] a = b)
    (h₂ : F^[n] b = c) : F^[n + m] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

/-- A halted configuration never leaves. -/
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Transitivity of \`EvalsToInTime\`, in the order of execution. -/
def evalsInTime_trans' {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) := by
  have h := EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂
  rw [Nat.add_comm m₂ m₁] at h
  exact h

/-- Monotonicity of \`EvalsToInTime\` in the bound. -/
def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

/-! ### The composed machine -/

section Comp

variable {α β γ : Type} {eα : FinEncoding α} {eβ : FinEncoding β} {eγ : FinEncoding γ}
variable {f : α → β} {g : β → γ}
variable (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g)

/-- Stacks of the composed machine: stacks of the first machine, stacks of the second, and one
auxiliary stack. -/
abbrev CK : Type := (h1.tm.K ⊕ h2.tm.K) ⊕ Unit

/-- Alphabets of the composed stacks. -/
def CΓ : CK h1 h2 → Type
  | Sum.inl (Sum.inl k) => h1.tm.Γ k
  | Sum.inl (Sum.inr k) => h2.tm.Γ k
  | Sum.inr _ => h2.tm.Γ h2.tm.k₀

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
instance instDecEqK1 : DecidableEq h1.tm.K := h1.tm.kDecidableEq
instance instDecEqK2 : DecidableEq h2.tm.K := h2.tm.kDecidableEq
instance instDecEqCK : DecidableEq (CK h1 h2) := inferInstance
instance instFintypeCK : Fintype (CK h1 h2) := inferInstance

/-- Labels of the composed machine. -/
inductive CL
  | l1 : h1.tm.Λ → CL
  | l2 : h2.tm.Λ → CL
  | c1 : CL
  | c2 : CL
  | c3 : CL
  | c4 : CL
  | start2 : CL
  | fin : CL

/-- The labels as a sum type. -/
def clEquiv : CL h1 h2 ≃ ((h1.tm.Λ ⊕ h2.tm.Λ) ⊕ (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)) where
  toFun
    | CL.l1 l => Sum.inl (Sum.inl l)
    | CL.l2 l => Sum.inl (Sum.inr l)
    | CL.c1 => Sum.inr (Sum.inl ())
    | CL.c2 => Sum.inr (Sum.inr (Sum.inl ()))
    | CL.c3 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | CL.c4 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | CL.start2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    | CL.fin => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
  invFun
    | Sum.inl (Sum.inl l) => CL.l1 l
    | Sum.inl (Sum.inr l) => CL.l2 l
    | Sum.inr (Sum.inl ()) => CL.c1
    | Sum.inr (Sum.inr (Sum.inl ())) => CL.c2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => CL.c3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => CL.c4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => CL.start2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => CL.fin
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ((_ | _) | (_ | _ | _ | _ | _ | _)) <;> rfl

instance instFintypeCL : Fintype (CL h1 h2) := Fintype.ofEquiv _ (clEquiv h1 h2).symm


/-- State of the composed machine: state of the first machine, state of the second, and a buffer
for the intermediate alphabet. -/
abbrev CS : Type := h1.tm.σ × h2.tm.σ × Option (h2.tm.Γ h2.tm.k₀)

instance instFintypeΓ2 : Fintype (h2.tm.Γ h2.tm.k₀) := h2.tm.Γk₀Fin
instance instFintypeCS : Fintype (CS h1 h2) := inferInstance

/-- Retyping a symbol of the first machine's output stack as a symbol of the second machine's
input stack (both encode the intermediate type \`β\`). -/
def retype (x : h1.tm.Γ h1.tm.k₁) : h2.tm.Γ h2.tm.k₀ :=
  h2.inputAlphabet.invFun (h1.outputAlphabet x)

/-- Store the buffer from a popped symbol of the first machine's output stack. -/
def setBuf1 (v : CS h1 h2) (o : Option (h1.tm.Γ h1.tm.k₁)) : CS h1 h2 :=
  (v.1, v.2.1, o.map (retype h1 h2))

/-- Store the buffer from a popped symbol of the auxiliary stack. -/
def setBuf2 (v : CS h1 h2) (o : Option (h2.tm.Γ h2.tm.k₀)) : CS h1 h2 :=
  (v.1, v.2.1, o)

/-- Push the buffer (with a default, used only on an unreachable branch). -/
def pushBuf (d : h2.tm.Γ h2.tm.k₀) (v : CS h1 h2) : h2.tm.Γ h2.tm.k₀ :=
  v.2.2.getD d

open TM2.Stmt

set_option linter.unusedVariables false in
/-- The copy phase, when the intermediate alphabet is nonempty. -/
def copyProgNE (d : h2.tm.Γ h2.tm.k₀) : CL h1 h2 → Stmt (CΓ h1 h2) (CL h1 h2) (CS h1 h2)
  | CL.c1 => pop (Sum.inl (Sum.inl h1.tm.k₁)) (setBuf1 h1 h2)
      (branch (fun v => v.2.2.isSome)
        (goto fun _ => CL.c2)
        (goto fun _ => CL.c3))
  | CL.c2 => push (Sum.inr ()) (pushBuf h1 h2 d) (goto fun _ => CL.c1)
  | CL.c3 => pop (Sum.inr ()) (setBuf2 h1 h2)
      (branch (fun v => v.2.2.isSome)
        (goto fun _ => CL.c4)
        (goto fun _ => CL.start2))
  | CL.c4 => push (Sum.inl (Sum.inr h2.tm.k₀)) (pushBuf h1 h2 d) (goto fun _ => CL.c3)
  | l => halt

/-- The copy phase, when the intermediate alphabet is empty: every stack involved is empty, so
just jump to the second machine. -/
def copyProgE : CL h1 h2 → Stmt (CΓ h1 h2) (CL h1 h2) (CS h1 h2)
  | CL.c1 => goto fun _ => CL.start2
  | _ => halt

/-- Lift a statement of the first machine. -/
def lift1 : Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ → Stmt (CΓ h1 h2) (CL h1 h2) (CS h1 h2)
  | Stmt.push k a q => Stmt.push (Sum.inl (Sum.inl k)) (fun v => a v.1) (lift1 q)
  | Stmt.peek k a q => Stmt.peek (Sum.inl (Sum.inl k)) (fun v o => (a v.1 o, v.2)) (lift1 q)
  | Stmt.pop k a q => Stmt.pop (Sum.inl (Sum.inl k)) (fun v o => (a v.1 o, v.2)) (lift1 q)
  | Stmt.load a q => Stmt.load (fun v => (a v.1, v.2)) (lift1 q)
  | Stmt.branch a q₁ q₂ => Stmt.branch (fun v => a v.1) (lift1 q₁) (lift1 q₂)
  | Stmt.goto l => Stmt.goto fun v => CL.l1 (l v.1)
  | Stmt.halt => Stmt.goto fun _ => CL.c1

/-- Lift a statement of the second machine. -/
def lift2 : Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ → Stmt (CΓ h1 h2) (CL h1 h2) (CS h1 h2)
  | Stmt.push k a q => Stmt.push (Sum.inl (Sum.inr k)) (fun v => a v.2.1) (lift2 q)
  | Stmt.peek k a q => Stmt.peek (Sum.inl (Sum.inr k)) (fun v o => (v.1, a v.2.1 o, v.2.2)) (lift2 q)
  | Stmt.pop k a q => Stmt.pop (Sum.inl (Sum.inr k)) (fun v o => (v.1, a v.2.1 o, v.2.2)) (lift2 q)
  | Stmt.load a q => Stmt.load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | Stmt.branch a q₁ q₂ => Stmt.branch (fun v => a v.2.1) (lift2 q₁) (lift2 q₂)
  | Stmt.goto l => Stmt.goto fun v => CL.l2 (l v.2.1)
  | Stmt.halt => Stmt.goto fun _ => CL.fin

/-- The program of the composed machine. -/
noncomputable def compProg : CL h1 h2 → Stmt (CΓ h1 h2) (CL h1 h2) (CS h1 h2)
  | CL.l1 l => lift1 h1 h2 (h1.tm.m l)
  | CL.l2 l => lift2 h1 h2 (h2.tm.m l)
  | CL.start2 => load (fun _ => (h1.tm.initialState, h2.tm.initialState, none))
      (goto fun _ => CL.l2 h2.tm.main)
  | CL.fin => load (fun _ => (h1.tm.initialState, h2.tm.initialState, none)) halt
  | l =>
    open Classical in
    if hd : Nonempty (h2.tm.Γ h2.tm.k₀) then copyProgNE h1 h2 (Classical.choice hd) l
    else copyProgE h1 h2 l

/-- The composed machine. -/
noncomputable def compTM : FinTM2 where
  K := CK h1 h2
  k₀ := Sum.inl (Sum.inl h1.tm.k₀)
  k₁ := Sum.inl (Sum.inr h2.tm.k₁)
  Γ := CΓ h1 h2
  Λ := CL h1 h2
  ΛFin := inferInstance
  main := CL.l1 h1.tm.main
  σ := CS h1 h2
  initialState := (h1.tm.initialState, h2.tm.initialState, none)
  Γk₀Fin := h1.tm.Γk₀Fin
  m := compProg h1 h2

/-! ### Configurations of the composed machine -/

/-- A configuration of the composed machine, spelled out. -/
def mkC (l : Option (CL h1 h2)) (v : CS h1 h2) (S : ∀ k, List (CΓ h1 h2 k)) :
    TM2.Cfg (CΓ h1 h2) (CL h1 h2) (CS h1 h2) := ⟨l, v, S⟩

/-- Stacks of the composed machine during the first phase, second phase or at the end: the stacks
of the first machine, the stacks of the second, and the auxiliary stack. -/
def stkC (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    ∀ k, List (CΓ h1 h2 k)
  | Sum.inl (Sum.inl k) => S1 k
  | Sum.inl (Sum.inr k) => S2 k
  | Sum.inr _ => A

lemma stkC_l1 (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) (k : h1.tm.K) : stkC h1 h2 S1 S2 A (Sum.inl (Sum.inl k)) = S1 k :=
  rfl
lemma stkC_l2 (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) (k : h2.tm.K) : stkC h1 h2 S1 S2 A (Sum.inl (Sum.inr k)) = S2 k :=
  rfl
lemma stkC_aux (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) : stkC h1 h2 S1 S2 A (Sum.inr ()) = A :=
  rfl

lemma update_stkC_l1 (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) (k : h1.tm.K) (L : List (h1.tm.Γ k)) :
    Function.update (stkC h1 h2 S1 S2 A) (Sum.inl (Sum.inl k)) L =
      stkC h1 h2 (Function.update S1 k L) S2 A := by
  funext x
  rcases x with (k' | k') | u
  · by_cases hk : k' = k
    · subst hk; simp [stkC]
    · have : (Sum.inl (Sum.inl k') : CK h1 h2) ≠ Sum.inl (Sum.inl k) := by simpa using hk
      rw [Function.update_of_ne this]
      simp [stkC, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_of_ne (by simp)]
    rfl

lemma update_stkC_l2 (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) (k : h2.tm.K) (L : List (h2.tm.Γ k)) :
    Function.update (stkC h1 h2 S1 S2 A) (Sum.inl (Sum.inr k)) L =
      stkC h1 h2 S1 (Function.update S2 k L) A := by
  funext x
  rcases x with (k' | k') | u
  · rw [Function.update_of_ne (by simp)]
    rfl
  · by_cases hk : k' = k
    · subst hk; simp [stkC]
    · have : (Sum.inl (Sum.inr k') : CK h1 h2) ≠ Sum.inl (Sum.inr k) := by simpa using hk
      rw [Function.update_of_ne this]
      simp [stkC, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by simp)]
    rfl

lemma update_stkC_aux (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A L : List (h2.tm.Γ h2.tm.k₀)) :
    Function.update (stkC h1 h2 S1 S2 A) (Sum.inr ()) L = stkC h1 h2 S1 S2 L := by
  funext x
  rcases x with (k' | k') | u
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_of_ne (by simp)]
    rfl
  · cases u
    simp [stkC]

/-- The empty stack family of the second machine. -/
def emptyS2 : ∀ k, List (h2.tm.Γ k) := fun _ => []

/-- The empty stack family of the first machine. -/
def emptyS1 : ∀ k, List (h1.tm.Γ k) := fun _ => []

/-! ### Phase 1: simulating the first machine -/

/-- One macro-step of a lifted statement of the first machine. -/
lemma stepAux_lift1 (q : Stmt h1.tm.Γ h1.tm.Λ h1.tm.σ) (v : h1.tm.σ) (w : h2.tm.σ)
    (b : Option (h2.tm.Γ h2.tm.k₀)) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) :
    stepAux (lift1 h1 h2 q) (v, w, b) (stkC h1 h2 S1 S2 A) =
      (let d := stepAux q v S1
       mkC h1 h2 (match d.l with | some l => some (CL.l1 l) | none => some CL.c1)
         (d.var, w, b) (stkC h1 h2 d.stk S2 A)) := by
  induction q generalizing v S1 with
  | push k a q ih =>
    simp only [lift1, stepAux, stkC_l1, update_stkC_l1]
    rw [ih]
  | peek k a q ih =>
    simp only [lift1, stepAux, stkC_l1]
    rw [ih]
  | pop k a q ih =>
    simp only [lift1, stepAux, stkC_l1, update_stkC_l1]
    rw [ih]
  | load a q ih =>
    simp only [lift1, stepAux]
    rw [ih]
  | branch a q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, stepAux]
    cases h : a v
    · simp only [cond_false]
      exact ih₂ v S1
    · simp only [cond_true]
      exact ih₁ v S1
  | goto l =>
    simp only [lift1, stepAux]
    rfl
  | halt =>
    simp only [lift1, stepAux]
    rfl

/-- Configuration of the composite while the first machine is at configuration \`d\`. -/
def cfg1 (d : TM2.Cfg h1.tm.Γ h1.tm.Λ h1.tm.σ) : TM2.Cfg (CΓ h1 h2) (CL h1 h2) (CS h1 h2) :=
  mkC h1 h2 (match d.l with | some l => some (CL.l1 l) | none => some CL.c1)
    (d.var, h2.tm.initialState, none) (stkC h1 h2 d.stk (emptyS2 h2) [])

/-- One step of the first machine is one step of the composite. -/
lemma step_cfg1 (d : TM2.Cfg h1.tm.Γ h1.tm.Λ h1.tm.σ) (hd : d.l ≠ none) :
    TM2.step (compProg h1 h2) (cfg1 h1 h2 d) =
      some (cfg1 h1 h2 ((TM2.step h1.tm.m d).getD d)) := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => exact absurd rfl hd
  | some l =>
    simp only [cfg1, mkC, TM2.step, compProg]
    rw [stepAux_lift1]
    rfl

/-- The composite follows the first machine step by step, as long as the first machine has not
halted before the end. -/
lemma iterate_cfg1 (n : ℕ) (d d' : TM2.Cfg h1.tm.Γ h1.tm.Λ h1.tm.σ)
    (h : (flip bind (TM2.step h1.tm.m))^[n] (some d) = some d') :
    (flip bind (TM2.step (compProg h1 h2)))^[n] (some (cfg1 h1 h2 d)) =
      some (cfg1 h1 h2 d') := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    have hd : d.l ≠ none := by
      intro hl
      have hs : TM2.step h1.tm.m d = none := by
        obtain ⟨l, v, S⟩ := d
        simp only at hl
        subst hl
        rfl
      have e : (flip bind (TM2.step h1.tm.m)) (some d) = none := hs
      rw [e, iterate_bind_none] at h
      cases h
    have e1 : (flip bind (TM2.step h1.tm.m)) (some d) = TM2.step h1.tm.m d := rfl
    have e2 : (flip bind (TM2.step (compProg h1 h2))) (some (cfg1 h1 h2 d)) =
        TM2.step (compProg h1 h2) (cfg1 h1 h2 d) := rfl
    rw [e1] at h
    rw [e2, step_cfg1 h1 h2 d hd]
    cases hs : TM2.step h1.tm.m d with
    | none =>
      rw [hs, iterate_bind_none] at h
      cases h
    | some dm =>
      rw [hs] at h
      simp only [Option.getD_some]
      exact ih dm h

lemma initList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = stkWith tm.Γ tm.k₀ s := rfl

lemma haltList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = stkWith tm.Γ tm.k₁ s := rfl

/-- The initial configuration of the composite is the encoding of the initial configuration of
the first machine. -/
lemma initList_compTM (s : List (h1.tm.Γ h1.tm.k₀)) :
    initList (compTM h1 h2) s = cfg1 h1 h2 (initList h1.tm s) := by
  have hl : (initList h1.tm s).l = some h1.tm.main := rfl
  have hv : (initList h1.tm s).var = h1.tm.initialState := rfl
  simp only [cfg1, hl, hv]
  show mkC h1 h2 (some (CL.l1 h1.tm.main)) (h1.tm.initialState, h2.tm.initialState, none) _ =
    mkC h1 h2 (some (CL.l1 h1.tm.main)) (h1.tm.initialState, h2.tm.initialState, none) _
  congr 1
  funext x
  rcases x with (k | k) | u
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inl h1.tm.k₀)) s (Sum.inl (Sum.inl k)) =
      (initList h1.tm s).stk k
    rw [initList_stk]
    by_cases hk : k = h1.tm.k₀
    · subst hk; rw [stkWith_same, stkWith_same]
    · rw [stkWith_ne _ _ _ hk, stkWith_ne _ _ _ (by simpa using hk)]
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inl h1.tm.k₀)) s (Sum.inl (Sum.inr k)) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inl h1.tm.k₀)) s (Sum.inr u) = []
    rw [stkWith_ne _ _ _ (by simp)]

/-! ### The copy phase -/

lemma compProg_l1 (l : h1.tm.Λ) : compProg h1 h2 (CL.l1 l) = lift1 h1 h2 (h1.tm.m l) := rfl
lemma compProg_l2 (l : h2.tm.Λ) : compProg h1 h2 (CL.l2 l) = lift2 h1 h2 (h2.tm.m l) := rfl
lemma compProg_start2 : compProg h1 h2 CL.start2 =
    Stmt.load (fun _ => (h1.tm.initialState, h2.tm.initialState, none))
      (Stmt.goto fun _ => CL.l2 h2.tm.main) := rfl
lemma compProg_fin : compProg h1 h2 CL.fin =
    Stmt.load (fun _ => (h1.tm.initialState, h2.tm.initialState, none)) Stmt.halt := rfl

lemma compProg_copy_ne (hd : Nonempty (h2.tm.Γ h2.tm.k₀)) (l : CL h1 h2)
    (hl : l = CL.c1 ∨ l = CL.c2 ∨ l = CL.c3 ∨ l = CL.c4) :
    compProg h1 h2 l = copyProgNE h1 h2 (Classical.choice hd) l := by
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp [compProg, hd]

lemma compProg_copy_e (hd : ¬ Nonempty (h2.tm.Γ h2.tm.k₀)) :
    compProg h1 h2 CL.c1 = Stmt.goto fun _ => CL.start2 := by
  simp [compProg, hd, copyProgE]

/-- Configuration during copying: first-machine stacks \`S1\`, second-machine stacks \`S2\`,
auxiliary stack \`A\`. -/
def cfgC (l : CL h1 h2) (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k))
    (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.Cfg (CΓ h1 h2) (CL h1 h2) (CS h1 h2) :=
  mkC h1 h2 (some l) v (stkC h1 h2 S1 S2 A)

/-- The stack family of the first machine after it has halted with output \`L\`, with the output
stack replaced by \`L'\`. -/
def haltS1 (L' : List (h1.tm.Γ h1.tm.k₁)) : ∀ k, List (h1.tm.Γ k) := stkWith h1.tm.Γ h1.tm.k₁ L'

lemma haltS1_out (L' : List (h1.tm.Γ h1.tm.k₁)) : haltS1 h1 L' h1.tm.k₁ = L' :=
  stkWith_same _ _ _

lemma update_haltS1 (L L' : List (h1.tm.Γ h1.tm.k₁)) :
    Function.update (haltS1 h1 L) h1.tm.k₁ L' = haltS1 h1 L' := by
  funext k
  by_cases hk : k = h1.tm.k₁
  · subst hk; rw [Function.update_self]; exact (haltS1_out h1 L').symm
  · rw [Function.update_of_ne hk]
    exact (stkWith_ne _ _ _ hk).trans (stkWith_ne _ _ _ hk).symm

lemma haltList_eq_haltS1 (L : List (h1.tm.Γ h1.tm.k₁)) :
    (haltList h1.tm L).stk = haltS1 h1 L := rfl

/-- Retyping a list. -/
def retypeList (L : List (h1.tm.Γ h1.tm.k₁)) : List (h2.tm.Γ h2.tm.k₀) :=
  L.map (retype h1 h2)

section CopyNE

variable (hd : Nonempty (h2.tm.Γ h2.tm.k₀))
include hd

lemma copy_c1_cons (v : CS h1 h2) (x : h1.tm.Γ h1.tm.k₁) (L : List (h1.tm.Γ h1.tm.k₁))
    (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c1 v (haltS1 h1 (x :: L)) S2 A) =
      some (cfgC h1 h2 CL.c2 (v.1, v.2.1, some (retype h1 h2 x)) (haltS1 h1 L) S2 A) := by
  simp only [cfgC, mkC, TM2.step, compProg_copy_ne h1 h2 hd CL.c1 (Or.inl rfl), copyProgNE,
    stepAux, stkC_l1, haltS1_out, setBuf1, List.head?_cons, List.tail_cons, Option.map_some,
    Option.isSome_some, cond_true]
  rw [update_stkC_l1, update_haltS1]

lemma copy_c1_nil (v : CS h1 h2) (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c1 v (haltS1 h1 []) S2 A) =
      some (cfgC h1 h2 CL.c3 (v.1, v.2.1, none) (haltS1 h1 []) S2 A) := by
  simp only [cfgC, mkC, TM2.step, compProg_copy_ne h1 h2 hd CL.c1 (Or.inl rfl), copyProgNE,
    stepAux, stkC_l1, haltS1_out, setBuf1, List.head?_nil, List.tail_nil, Option.map_none,
    Option.isSome_none, cond_false]
  rw [update_stkC_l1, update_haltS1]

lemma copy_c2 (v : CS h1 h2) (b : h2.tm.Γ h2.tm.k₀) (S1 : ∀ k, List (h1.tm.Γ k))
    (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c2 (v.1, v.2.1, some b) S1 S2 A) =
      some (cfgC h1 h2 CL.c1 (v.1, v.2.1, some b) S1 S2 (b :: A)) := by
  simp only [cfgC, mkC, TM2.step,
    compProg_copy_ne h1 h2 hd CL.c2 (Or.inr (Or.inl rfl)), copyProgNE, stepAux, stkC_aux,
    pushBuf, Option.getD_some]
  rw [update_stkC_aux]

lemma copy_c3_cons (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (b : h2.tm.Γ h2.tm.k₀) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c3 v S1 S2 (b :: A)) =
      some (cfgC h1 h2 CL.c4 (v.1, v.2.1, some b) S1 S2 A) := by
  simp only [cfgC, mkC, TM2.step,
    compProg_copy_ne h1 h2 hd CL.c3 (Or.inr (Or.inr (Or.inl rfl))), copyProgNE, stepAux,
    stkC_aux, setBuf2, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkC_aux]

lemma copy_c3_nil (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c3 v S1 S2 []) =
      some (cfgC h1 h2 CL.start2 (v.1, v.2.1, none) S1 S2 []) := by
  simp only [cfgC, mkC, TM2.step,
    compProg_copy_ne h1 h2 hd CL.c3 (Or.inr (Or.inr (Or.inl rfl))), copyProgNE, stepAux,
    stkC_aux, setBuf2, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkC_aux]

lemma copy_c4 (v : CS h1 h2) (b : h2.tm.Γ h2.tm.k₀) (S1 : ∀ k, List (h1.tm.Γ k))
    (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c4 (v.1, v.2.1, some b) S1 S2 A) =
      some (cfgC h1 h2 CL.c3 (v.1, v.2.1, some b) S1
        (Function.update S2 h2.tm.k₀ (b :: S2 h2.tm.k₀)) A) := by
  simp only [cfgC, mkC, TM2.step,
    compProg_copy_ne h1 h2 hd CL.c4 (Or.inr (Or.inr (Or.inr rfl))), copyProgNE, stepAux,
    stkC_l2, pushBuf, Option.getD_some]
  rw [update_stkC_l2]

end CopyNE

/-- First half of the copy: move the output of the first machine onto the auxiliary stack. -/
lemma copy_first_half (hd : Nonempty (h2.tm.Γ h2.tm.k₀)) (L : List (h1.tm.Γ h1.tm.k₁)) :
    ∀ (v : CS h1 h2) (S2 : ∀ k, List (h2.tm.Γ k)) (A : List (h2.tm.Γ h2.tm.k₀)),
    (flip bind (TM2.step (compProg h1 h2)))^[2 * L.length + 1]
        (some (cfgC h1 h2 CL.c1 v (haltS1 h1 L) S2 A)) =
      some (cfgC h1 h2 CL.c3 (v.1, v.2.1, none) (haltS1 h1 []) S2
        ((retypeList h1 h2 L).reverse ++ A)) := by
  induction L with
  | nil =>
    intro v S2 A
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Function.iterate_one]
    have e : (flip bind (TM2.step (compProg h1 h2)))
        (some (cfgC h1 h2 CL.c1 v (haltS1 h1 []) S2 A)) =
        TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c1 v (haltS1 h1 []) S2 A) := rfl
    rw [e, copy_c1_nil h1 h2 hd]
    rfl
  | cons x L ih =>
    intro v S2 A
    have hlen : 2 * (x :: L).length + 1 = (2 * L.length + 1) + 1 + 1 := by
      simp [Nat.mul_succ]
    rw [hlen, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 : (flip bind (TM2.step (compProg h1 h2)))
        (some (cfgC h1 h2 CL.c1 v (haltS1 h1 (x :: L)) S2 A)) =
        TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c1 v (haltS1 h1 (x :: L)) S2 A) := rfl
    rw [e1, copy_c1_cons h1 h2 hd]
    have e2 : (flip bind (TM2.step (compProg h1 h2)))
        (some (cfgC h1 h2 CL.c2 (v.1, v.2.1, some (retype h1 h2 x)) (haltS1 h1 L) S2 A)) =
        TM2.step (compProg h1 h2)
          (cfgC h1 h2 CL.c2 (v.1, v.2.1, some (retype h1 h2 x)) (haltS1 h1 L) S2 A) := rfl
    rw [e2, copy_c2 h1 h2 hd]
    rw [ih]
    simp [retypeList, List.reverse_cons, List.append_assoc]

/-- Second half of the copy: move the auxiliary stack onto the input stack of the second
machine. -/
lemma copy_second_half (hd : Nonempty (h2.tm.Γ h2.tm.k₀)) (A : List (h2.tm.Γ h2.tm.k₀)) :
    ∀ (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k)),
    (flip bind (TM2.step (compProg h1 h2)))^[2 * A.length + 1]
        (some (cfgC h1 h2 CL.c3 v S1 S2 A)) =
      some (cfgC h1 h2 CL.start2 (v.1, v.2.1, none) S1
        (Function.update S2 h2.tm.k₀ (A.reverse ++ S2 h2.tm.k₀)) []) := by
  induction A with
  | nil =>
    intro v S1 S2
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Function.iterate_one]
    have e : (flip bind (TM2.step (compProg h1 h2))) (some (cfgC h1 h2 CL.c3 v S1 S2 [])) =
        TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c3 v S1 S2 []) := rfl
    rw [e, copy_c3_nil h1 h2 hd]
    simp
  | cons b A ih =>
    intro v S1 S2
    have hlen : 2 * (b :: A).length + 1 = (2 * A.length + 1) + 1 + 1 := by
      simp [Nat.mul_succ]
    rw [hlen, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 : (flip bind (TM2.step (compProg h1 h2))) (some (cfgC h1 h2 CL.c3 v S1 S2 (b :: A))) =
        TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c3 v S1 S2 (b :: A)) := rfl
    rw [e1, copy_c3_cons h1 h2 hd]
    have e2 : (flip bind (TM2.step (compProg h1 h2)))
        (some (cfgC h1 h2 CL.c4 (v.1, v.2.1, some b) S1 S2 A)) =
        TM2.step (compProg h1 h2) (cfgC h1 h2 CL.c4 (v.1, v.2.1, some b) S1 S2 A) := rfl
    rw [e2, copy_c4 h1 h2 hd]
    rw [ih]
    congr 3
    funext k
    by_cases hk : k = h2.tm.k₀
    · subst hk
      simp [List.reverse_cons, List.append_assoc]
    · simp [Function.update_of_ne hk]

/-- Initial stack family of the second machine, holding \`L\` on its input stack. -/
def initS2 (L : List (h2.tm.Γ h2.tm.k₀)) : ∀ k, List (h2.tm.Γ k) := stkWith h2.tm.Γ h2.tm.k₀ L

lemma initList_eq_initS2 (L : List (h2.tm.Γ h2.tm.k₀)) : (initList h2.tm L).stk = initS2 h2 L := rfl

lemma update_emptyS2_append_nil (L : List (h2.tm.Γ h2.tm.k₀)) :
    Function.update (emptyS2 h2) h2.tm.k₀ (L ++ emptyS2 h2 h2.tm.k₀) = initS2 h2 L := by
  funext k
  by_cases hk : k = h2.tm.k₀
  · subst hk
    rw [Function.update_self]
    show L ++ [] = stkWith h2.tm.Γ h2.tm.k₀ L h2.tm.k₀
    rw [stkWith_same, List.append_nil]
  · rw [Function.update_of_ne hk]
    exact (stkWith_ne _ _ _ hk).symm

lemma start2_step (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.start2 v S1 S2 A) =
      some (cfgC h1 h2 (CL.l2 h2.tm.main) (h1.tm.initialState, h2.tm.initialState, none) S1 S2 A) :=
  rfl

lemma fin_step (v : CS h1 h2) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) :
    TM2.step (compProg h1 h2) (cfgC h1 h2 CL.fin v S1 S2 A) =
      some (mkC h1 h2 none (h1.tm.initialState, h2.tm.initialState, none) (stkC h1 h2 S1 S2 A)) :=
  rfl

/-- Configuration of the composite while the second machine is at configuration \`d\`; the stacks
of the first machine are those left after copying (output stack emptied). -/
def cfg2 (d : TM2.Cfg h2.tm.Γ h2.tm.Λ h2.tm.σ) : TM2.Cfg (CΓ h1 h2) (CL h1 h2) (CS h1 h2) :=
  mkC h1 h2 (match d.l with | some l => some (CL.l2 l) | none => some CL.fin)
    (h1.tm.initialState, d.var, none) (stkC h1 h2 (haltS1 h1 []) d.stk [])

/-! ### Phase 2: simulating the second machine -/

/-- One macro-step of a lifted statement of the second machine. -/
lemma stepAux_lift2 (q : Stmt h2.tm.Γ h2.tm.Λ h2.tm.σ) (u : h1.tm.σ) (v : h2.tm.σ)
    (b : Option (h2.tm.Γ h2.tm.k₀)) (S1 : ∀ k, List (h1.tm.Γ k)) (S2 : ∀ k, List (h2.tm.Γ k))
    (A : List (h2.tm.Γ h2.tm.k₀)) :
    stepAux (lift2 h1 h2 q) (u, v, b) (stkC h1 h2 S1 S2 A) =
      (let d := stepAux q v S2
       mkC h1 h2 (match d.l with | some l => some (CL.l2 l) | none => some CL.fin)
         (u, d.var, b) (stkC h1 h2 S1 d.stk A)) := by
  induction q generalizing v S2 with
  | push k a q ih =>
    simp only [lift2, stepAux, stkC_l2, update_stkC_l2]
    rw [ih]
  | peek k a q ih =>
    simp only [lift2, stepAux, stkC_l2]
    rw [ih]
  | pop k a q ih =>
    simp only [lift2, stepAux, stkC_l2, update_stkC_l2]
    rw [ih]
  | load a q ih =>
    simp only [lift2, stepAux]
    rw [ih]
  | branch a q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, stepAux]
    cases h : a v
    · simp only [cond_false]
      exact ih₂ v S2
    · simp only [cond_true]
      exact ih₁ v S2
  | goto l =>
    simp only [lift2, stepAux]
    rfl
  | halt =>
    simp only [lift2, stepAux]
    rfl

/-- One step of the second machine is one step of the composite. -/
lemma step_cfg2 (d : TM2.Cfg h2.tm.Γ h2.tm.Λ h2.tm.σ) (hd : d.l ≠ none) :
    TM2.step (compProg h1 h2) (cfg2 h1 h2 d) =
      some (cfg2 h1 h2 ((TM2.step h2.tm.m d).getD d)) := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => exact absurd rfl hd
  | some l =>
    simp only [cfg2, mkC, TM2.step, compProg]
    rw [stepAux_lift2]
    rfl

/-- The composite follows the second machine step by step. -/
lemma iterate_cfg2 (n : ℕ) (d d' : TM2.Cfg h2.tm.Γ h2.tm.Λ h2.tm.σ)
    (h : (flip bind (TM2.step h2.tm.m))^[n] (some d) = some d') :
    (flip bind (TM2.step (compProg h1 h2)))^[n] (some (cfg2 h1 h2 d)) =
      some (cfg2 h1 h2 d') := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    have hd : d.l ≠ none := by
      intro hl
      have hs : TM2.step h2.tm.m d = none := by
        obtain ⟨l, v, S⟩ := d
        simp only at hl
        subst hl
        rfl
      have e : (flip bind (TM2.step h2.tm.m)) (some d) = none := hs
      rw [e, iterate_bind_none] at h
      cases h
    have e1 : (flip bind (TM2.step h2.tm.m)) (some d) = TM2.step h2.tm.m d := rfl
    have e2 : (flip bind (TM2.step (compProg h1 h2))) (some (cfg2 h1 h2 d)) =
        TM2.step (compProg h1 h2) (cfg2 h1 h2 d) := rfl
    rw [e1] at h
    rw [e2, step_cfg2 h1 h2 d hd]
    cases hs : TM2.step h2.tm.m d with
    | none =>
      rw [hs, iterate_bind_none] at h
      cases h
    | some dm =>
      rw [hs] at h
      simp only [Option.getD_some]
      exact ih dm h

/-! ### Putting the phases together -/

lemma retypeList_output (b : β) :
    retypeList h1 h2 (List.map h1.outputAlphabet.invFun (eβ.encode b)) =
      List.map h2.inputAlphabet.invFun (eβ.encode b) := by
  simp [retypeList, retype, List.map_map, Function.comp_def]

/-- The configuration reached when the first machine has halted with output \`L\`. -/
lemma cfg1_haltList (L : List (h1.tm.Γ h1.tm.k₁)) :
    cfg1 h1 h2 (haltList h1.tm L) =
      cfgC h1 h2 CL.c1 (h1.tm.initialState, h2.tm.initialState, none) (haltS1 h1 L)
        (emptyS2 h2) [] := rfl

lemma cfg2_initList (L : List (h2.tm.Γ h2.tm.k₀)) :
    cfg2 h1 h2 (initList h2.tm L) =
      cfgC h1 h2 (CL.l2 h2.tm.main) (h1.tm.initialState, h2.tm.initialState, none)
        (haltS1 h1 []) (initS2 h2 L) [] := rfl

/-- The composite machine's step function is the step function of its program. -/
lemma compTM_step : (compTM h1 h2).step = TM2.step (compProg h1 h2) := rfl

/-- The final configuration of the composite is the encoding of the final configuration of the
second machine, followed by the state reset. -/
lemma haltList_compTM (L : List (h2.tm.Γ h2.tm.k₁)) :
    haltList (compTM h1 h2) L =
      mkC h1 h2 none (h1.tm.initialState, h2.tm.initialState, none)
        (stkC h1 h2 (haltS1 h1 []) (haltList h2.tm L).stk []) := by
  show mkC h1 h2 none (h1.tm.initialState, h2.tm.initialState, none) _ = _
  congr 1
  funext x
  rcases x with (k | k) | u
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inr h2.tm.k₁)) L (Sum.inl (Sum.inl k)) = haltS1 h1 [] k
    rw [stkWith_ne _ _ _ (by simp)]
    show [] = stkWith h1.tm.Γ h1.tm.k₁ [] k
    by_cases hk : k = h1.tm.k₁
    · subst hk; rw [stkWith_same]
    · rw [stkWith_ne _ _ _ hk]
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inr h2.tm.k₁)) L (Sum.inl (Sum.inr k)) =
      (haltList h2.tm L).stk k
    rw [haltList_stk]
    by_cases hk : k = h2.tm.k₁
    · subst hk; rw [stkWith_same, stkWith_same]
    · rw [stkWith_ne _ _ _ hk, stkWith_ne _ _ _ (by simpa using hk)]
  · show stkWith (CΓ h1 h2) (Sum.inl (Sum.inr h2.tm.k₁)) L (Sum.inr u) = []
    rw [stkWith_ne _ _ _ (by simp)]

/-- The halted configuration of the second machine, encoded, is at label \`fin\`. -/
lemma cfg2_haltList (L : List (h2.tm.Γ h2.tm.k₁)) :
    cfg2 h1 h2 (haltList h2.tm L) =
      cfgC h1 h2 CL.fin (h1.tm.initialState, h2.tm.initialState, none) (haltS1 h1 [])
        (haltList h2.tm L).stk [] := rfl

/-- The copy phase and the start of the second machine, nonempty intermediate alphabet. -/
lemma copy_phase_ne (hd : Nonempty (h2.tm.Γ h2.tm.k₀)) (L : List (h1.tm.Γ h1.tm.k₁))
    (v : CS h1 h2) :
    (flip bind (TM2.step (compProg h1 h2)))^[1 + (2 * L.length + 1 + (2 * L.length + 1))]
        (some (cfgC h1 h2 CL.c1 v (haltS1 h1 L) (emptyS2 h2) [])) =
      some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 L))) := by
  have hlen : (retypeList h1 h2 L).reverse.length = L.length := by simp [retypeList]
  have hA := copy_second_half h1 h2 hd (retypeList h1 h2 L).reverse
    (v.1, v.2.1, none) (haltS1 h1 []) (emptyS2 h2)
  rw [hlen, List.reverse_reverse, update_emptyS2_append_nil] at hA
  have hstart : (flip bind (TM2.step (compProg h1 h2)))^[1]
      (some (cfgC h1 h2 CL.start2 (v.1, v.2.1, none) (haltS1 h1 [])
        (initS2 h2 (retypeList h1 h2 L)) [])) =
      some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 L))) := by
    rw [Function.iterate_one, cfg2_initList]
    rfl
  exact iterate_chain _ (iterate_chain _ (by simpa using copy_first_half h1 h2 hd L v (emptyS2 h2) []) hA) hstart

/-- The copy phase and the start of the second machine, empty intermediate alphabet. -/
lemma copy_phase_e (hd : ¬ Nonempty (h2.tm.Γ h2.tm.k₀)) (L : List (h1.tm.Γ h1.tm.k₁))
    (v : CS h1 h2) :
    (flip bind (TM2.step (compProg h1 h2)))^[1 + 1]
        (some (cfgC h1 h2 CL.c1 v (haltS1 h1 L) (emptyS2 h2) [])) =
      some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 L))) := by
  have hL : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ => hd ⟨retype h1 h2 x⟩
  have hR : retypeList h1 h2 L = [] := by rw [hL]; rfl
  have hS : emptyS2 h2 = initS2 h2 [] := by
    funext k
    by_cases hk : k = h2.tm.k₀
    · subst hk; exact (stkWith_same _ _ _).symm
    · exact (stkWith_ne _ _ _ hk).symm
  have e1 : (flip bind (TM2.step (compProg h1 h2)))^[1]
      (some (cfgC h1 h2 CL.c1 v (haltS1 h1 L) (emptyS2 h2) [])) =
      some (cfgC h1 h2 CL.start2 v (haltS1 h1 L) (emptyS2 h2) []) := by
    rw [Function.iterate_one]
    show some (stepAux (compProg h1 h2 CL.c1) v _) = _
    rw [compProg_copy_e h1 h2 hd]
    rfl
  have e2 : (flip bind (TM2.step (compProg h1 h2)))^[1]
      (some (cfgC h1 h2 CL.start2 v (haltS1 h1 L) (emptyS2 h2) [])) =
      some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 L))) := by
    rw [Function.iterate_one, hR, hL, hS, cfg2_initList]
    rfl
  exact iterate_chain _ e1 e2

/-- End of the second phase: from the encoded halted configuration of the second machine, one
more step resets the state and halts. -/
lemma fin_phase (L : List (h2.tm.Γ h2.tm.k₁)) :
    (flip bind (TM2.step (compProg h1 h2)))^[1] (some (cfg2 h1 h2 (haltList h2.tm L))) =
      some (haltList (compTM h1 h2) L) := by
  rw [Function.iterate_one, cfg2_haltList, haltList_compTM]
  rfl

/-- The whole run of the composite machine, given runs of both machines. -/
lemma comp_run (a : α) (hle : List (h1.tm.Γ h1.tm.k₁))
    (n₁ n₂ : ℕ)
    (hr₁ : (flip bind h1.tm.step)^[n₁] (some (initList h1.tm (List.map h1.inputAlphabet.invFun (eα.encode a)))) =
      some (haltList h1.tm hle))
    (hhle : hle = List.map h1.outputAlphabet.invFun (eβ.encode (f a)))
    (hr₂ : (flip bind h2.tm.step)^[n₂]
      (some (initList h2.tm (List.map h2.inputAlphabet.invFun (eβ.encode (f a))))) =
      some (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ.encode (g (f a)))))) :
    ∃ N, N ≤ n₁ + (4 * hle.length + 3) + n₂ + 1 ∧
      (flip bind (compTM h1 h2).step)^[N]
        (some (initList (compTM h1 h2) (List.map h1.inputAlphabet.invFun (eα.encode a)))) =
      some (haltList (compTM h1 h2) (List.map h2.outputAlphabet.invFun (eγ.encode (g (f a))))) := by
  have hstep1 : h1.tm.step = TM2.step h1.tm.m := rfl
  have hstep2 : h2.tm.step = TM2.step h2.tm.m := rfl
  rw [hstep1] at hr₁
  rw [hstep2] at hr₂
  have h1run := iterate_cfg1 h1 h2 n₁ _ _ hr₁
  rw [← initList_compTM, cfg1_haltList] at h1run
  have h2run := iterate_cfg2 h1 h2 n₂ _ _ hr₂
  have hcopy : ∃ M, M ≤ 4 * hle.length + 3 ∧
      (flip bind (TM2.step (compProg h1 h2)))^[M]
        (some (cfgC h1 h2 CL.c1 (h1.tm.initialState, h2.tm.initialState, none) (haltS1 h1 hle)
          (emptyS2 h2) [])) =
      some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 hle))) := by
    by_cases hd : Nonempty (h2.tm.Γ h2.tm.k₀)
    · refine ⟨1 + (2 * hle.length + 1 + (2 * hle.length + 1)), by omega, ?_⟩
      exact copy_phase_ne h1 h2 hd hle (h1.tm.initialState, h2.tm.initialState, none)
    · refine ⟨1 + 1, by omega, ?_⟩
      exact copy_phase_e h1 h2 hd hle (h1.tm.initialState, h2.tm.initialState, none)
  obtain ⟨M, hM, hcopy⟩ := hcopy
  have hre : retypeList h1 h2 hle = List.map h2.inputAlphabet.invFun (eβ.encode (f a)) := by
    rw [hhle]
    exact retypeList_output h1 h2 (f a)
  refine ⟨1 + (n₂ + (M + n₁)), by omega, ?_⟩
  rw [compTM_step]
  have h2run' : (flip bind (TM2.step (compProg h1 h2)))^[n₂]
      (some (cfg2 h1 h2 (initList h2.tm (retypeList h1 h2 hle)))) =
      some (cfg2 h1 h2 (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ.encode (g (f a)))))) := by
    rw [hre]; exact h2run
  exact iterate_chain _ (iterate_chain _ (iterate_chain _ h1run hcopy) h2run')
    (fin_phase h1 h2 _)

/-- Time polynomial of the composed machine. -/
noncomputable def compTimePoly : Polynomial ℕ :=
  h1.time + Polynomial.C 4 * outputBoundPoly h1.tm h1.time + Polynomial.C 3 +
    h2.time.comp (outputBoundPoly h1.tm h1.time) + 1

lemma compTimePoly_eval (n : ℕ) :
    (compTimePoly h1 h2).eval n =
      h1.time.eval n + 4 * (outputBoundPoly h1.tm h1.time).eval n + 3 +
        (h2.time.comp (outputBoundPoly h1.tm h1.time)).eval n + 1 := by
  simp [compTimePoly]

/-- **Composition of polynomial-time \`FinTM2\` machines.** This is exactly the statement of
Mathlib's \`proof_wanted TM2ComputableInPolyTime.comp\` (pinned Mathlib \`v4.22.0\`). -/
noncomputable def tm2ComputableInPolyTime_comp :
    TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h1 h2
  inputAlphabet := h1.inputAlphabet
  outputAlphabet := h2.outputAlphabet
  time := compTimePoly h1 h2
  outputsFun a := by
    obtain ⟨⟨n₁, hr₁⟩, hn₁⟩ := h1.outputsFun a
    obtain ⟨⟨n₂, hr₂⟩, hn₂⟩ := h2.outputsFun (f a)
    simp only [Option.map_some] at hr₁ hr₂
    have hex := comp_run h1 h2 a (List.map h1.outputAlphabet.invFun (eβ.encode (f a))) n₁ n₂ hr₁ rfl hr₂
    let N := hex.choose
    have hN := hex.choose_spec.1
    have hrun := hex.choose_spec.2
    refine ⟨⟨N, ?_⟩, ?_⟩
    · simp only [Option.map_some]
      exact hrun
    · -- length bound on the intermediate output
      have hlen : (List.map h1.outputAlphabet.invFun (eβ.encode (f a))).length ≤
          (eα.encode a).length + finTM2MaxPushes h1.tm * h1.time.eval (eα.encode a).length := by
        have hb := finTM2_evalsToInTime_length_le h1.tm _ _ _ (h1.outputsFun a) h1.tm.k₁
        have hi : ((initList h1.tm (List.map h1.inputAlphabet.invFun (eα.encode a))).stk
            h1.tm.k₁).length ≤ (eα.encode a).length := by
          rw [initList_stk]
          by_cases hk : h1.tm.k₁ = h1.tm.k₀
          · rw [hk, stkWith_same, List.length_map]
          · rw [stkWith_ne _ _ _ hk]
            simp
        have ho : ((haltList h1.tm (List.map h1.outputAlphabet.invFun (eβ.encode (f a)))).stk
            h1.tm.k₁).length = (List.map h1.outputAlphabet.invFun (eβ.encode (f a))).length := by
          rw [haltList_stk, stkWith_same]
        rw [ho] at hb
        have hm : finTM2MaxPushes h1.tm * n₁ ≤
            finTM2MaxPushes h1.tm * h1.time.eval (eα.encode a).length :=
          Nat.mul_le_mul_left _ hn₁
        omega
      set n := (eα.encode a).length
      set m := (List.map h1.outputAlphabet.invFun (eβ.encode (f a))).length
      have hQ : (outputBoundPoly h1.tm h1.time).eval n = n + finTM2MaxPushes h1.tm * h1.time.eval n := by
        simp [outputBoundPoly]
      have hmQ : m ≤ (outputBoundPoly h1.tm h1.time).eval n := by rw [hQ]; exact hlen
      have hg : n₂ ≤ (h2.time.comp (outputBoundPoly h1.tm h1.time)).eval n := by
        rw [Polynomial.eval_comp]
        refine le_trans hn₂ (nat_poly_eval_mono _ ?_)
        have hmm : (eβ.encode (f a)).length = m := by simp [m]
        rw [hmm]
        exact hmQ
      have hmf : 4 * m ≤ 4 * (outputBoundPoly h1.tm h1.time).eval n := Nat.mul_le_mul_left _ hmQ
      rw [compTimePoly_eval]
      have hsteps : ({ steps := N, evals_in_steps := hrun } : EvalsTo _ _ _).steps = N := rfl
      show N ≤ _
      dsimp only [n, m] at *
      omega

/-- The named hypothesis \`PolyTimeComp\` of \`TM2Hyp.lean\` is a theorem. -/
theorem polyTimeComp : PolyTimeComp := by
  intro α β γ ea eb ec f g hf hg
  obtain ⟨h1⟩ := hf
  obtain ⟨h2⟩ := hg
  exact ⟨tm2ComputableInPolyTime_comp h1 h2⟩

/-- \`TM2ComputableInPolyTime\` is closed under composition (nonemptiness form). -/
theorem nonempty_tm2ComputableInPolyTime_comp
    (hf : Nonempty (TM2ComputableInPolyTime eα eβ f))
    (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) :=
  ⟨tm2ComputableInPolyTime_comp hf.some hg.some⟩

#print axioms tm2ComputableInPolyTime_comp
#print axioms polyTimeComp
#print axioms nonempty_tm2ComputableInPolyTime_comp

end Comp


end EllipticCurve_y2_x3_x2_12.A2Follow
