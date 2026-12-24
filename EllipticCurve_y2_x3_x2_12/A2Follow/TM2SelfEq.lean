/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import EllipticCurve_y2_x3_x2_12.A2Follow.TM2PolyComp
import EllipticCurve_y2_x3_x2_12.A2Follow.Complexity

/-!
# The duplicate-and-compare gadget (\`PolyTimeSelfEq\`) and bit-string combinators

Milestone 2 toward discharging the named hypothesis \`Hyp_NP_witness_finder\`
(see \`docs/A2_BRIDGE_PLAN.md\`).

* \`polyTimeSelfEq : PolyTimeSelfEq\`: for every polynomial-time \`h : List Bool → List Bool\`,
  the map \`w ↦ decide (h w = w)\` is computed by a polynomial-time \`FinTM2\`. The machine keeps a
  copy of its input on a saved stack, runs \`h\`, reverses the saved copy, compares it symbol by
  symbol (through the input and output alphabet equivalences) with the output of \`h\`, and writes
  the answer on a fresh output stack.
* \`distinguisher_is_polytime_uncond\` and \`full_prg_distinguisher_reduction_uncond\`: the
  distinguisher theorems of \`TM2Hyp.lean\`, with both named hypotheses discharged by
  \`polyTimeComp\` (from \`TM2PolyComp.lean\`) and \`polyTimeSelfEq\`.
* Bit-string combinators: constant maps, appending or prepending a fixed bit string, reversal,
  and the self-delimiting pairing maps \`w ↦ pairBits w c\` and \`w ↦ pairBits c w\`.

**Nothing here proves \`Hyp_NP_witness_finder\`, \`Hyp_DL_verifier_in_NP\`,
\`HardCurveGenerator\` (Conjecture A2) or \`PneNP\`; all remain open.**
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

open Computability Turing Turing.TM2

/-- The bit alphabet of \`finEncodingListBool\` is \`Bool\`, but instance search does not unfold the
projection; this instance supplies decidable equality on it. -/
instance instDecEqBits : DecidableEq LiuPass.finEncodingListBool.Γ :=
  inferInstanceAs (DecidableEq Bool)

/-! ### The self-equality machine -/

section SelfEq

variable {h : List Bool → List Bool}
variable (hh : TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool h)

/-- Stacks of the self-equality machine: the stacks of the machine for \`h\`, a saved copy of the
input, an auxiliary stack, and a fresh Boolean output stack. -/
abbrev EK : Type := hh.tm.K ⊕ (Unit ⊕ Unit ⊕ Unit)

/-- Alphabets of the stacks. -/
def EΓ : EK hh → Type
  | Sum.inl k => hh.tm.Γ k
  | Sum.inr (Sum.inl _) => hh.tm.Γ hh.tm.k₀
  | Sum.inr (Sum.inr (Sum.inl _)) => hh.tm.Γ hh.tm.k₀
  | Sum.inr (Sum.inr (Sum.inr _)) => Bool

/-- The input stack of \`h\`. -/
abbrev kIn : EK hh := Sum.inl hh.tm.k₀
/-- The output stack of \`h\`. -/
abbrev kOut : EK hh := Sum.inl hh.tm.k₁
/-- The saved copy of the input. -/
abbrev kSaved : EK hh := Sum.inr (Sum.inl ())
/-- The auxiliary stack. -/
abbrev kAux : EK hh := Sum.inr (Sum.inr (Sum.inl ()))
/-- The fresh output stack. -/
abbrev kAns : EK hh := Sum.inr (Sum.inr (Sum.inr ()))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
instance instDecEqKE : DecidableEq hh.tm.K := hh.tm.kDecidableEq
instance instDecEqEK : DecidableEq (EK hh) := inferInstance

/-- Labels of the self-equality machine. -/
inductive EL
  | dupPop : EL
  | dupPush : EL
  | restorePop : EL
  | restorePush : EL
  | startH : EL
  | runH : hh.tm.Λ → EL
  | revPop : EL
  | revPush : EL
  | cmpA : EL
  | cmpB : EL
  | checkOut : EL
  | drainOut : EL
  | drainAux : EL
  | writeT : EL
  | writeF : EL
  | fin : EL

/-- The labels as a sum type. -/
def elEquiv : EL hh ≃ (hh.tm.Λ ⊕ Fin 15) where
  toFun
    | EL.runH l => Sum.inl l
    | EL.dupPop => Sum.inr 0
    | EL.dupPush => Sum.inr 1
    | EL.restorePop => Sum.inr 2
    | EL.restorePush => Sum.inr 3
    | EL.startH => Sum.inr 4
    | EL.revPop => Sum.inr 5
    | EL.revPush => Sum.inr 6
    | EL.cmpA => Sum.inr 7
    | EL.cmpB => Sum.inr 8
    | EL.checkOut => Sum.inr 9
    | EL.drainOut => Sum.inr 10
    | EL.drainAux => Sum.inr 11
    | EL.writeT => Sum.inr 12
    | EL.writeF => Sum.inr 13
    | EL.fin => Sum.inr 14
  invFun
    | Sum.inl l => EL.runH l
    | Sum.inr ⟨0, _⟩ => EL.dupPop
    | Sum.inr ⟨1, _⟩ => EL.dupPush
    | Sum.inr ⟨2, _⟩ => EL.restorePop
    | Sum.inr ⟨3, _⟩ => EL.restorePush
    | Sum.inr ⟨4, _⟩ => EL.startH
    | Sum.inr ⟨5, _⟩ => EL.revPop
    | Sum.inr ⟨6, _⟩ => EL.revPush
    | Sum.inr ⟨7, _⟩ => EL.cmpA
    | Sum.inr ⟨8, _⟩ => EL.cmpB
    | Sum.inr ⟨9, _⟩ => EL.checkOut
    | Sum.inr ⟨10, _⟩ => EL.drainOut
    | Sum.inr ⟨11, _⟩ => EL.drainAux
    | Sum.inr ⟨12, _⟩ => EL.writeT
    | Sum.inr ⟨13, _⟩ => EL.writeF
    | Sum.inr ⟨14, _⟩ => EL.fin
    | Sum.inr ⟨n + 15, hn⟩ => absurd hn (by omega)
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (l | ⟨n, hn⟩)
    · rfl
    · interval_cases n <;> rfl

instance instFintypeEL : Fintype (EL hh) := Fintype.ofEquiv _ (elEquiv hh).symm

/-- State: the state of \`h\`, a buffer for input-alphabet symbols, a buffer for output-alphabet
symbols. -/
abbrev ES : Type := hh.tm.σ × Option (hh.tm.Γ hh.tm.k₀) × Option (hh.tm.Γ hh.tm.k₁)

instance instFintypeΓin : Fintype (hh.tm.Γ hh.tm.k₀) := hh.tm.Γk₀Fin
instance instFintypeΓout : Fintype (hh.tm.Γ hh.tm.k₁) :=
  Fintype.ofEquiv Bool hh.outputAlphabet.symm
instance instFintypeES : Fintype (ES hh) := inferInstance

/-- The initial state. -/
def esInit : ES hh := (hh.tm.initialState, none, none)

/-- Store a popped input-alphabet symbol. -/
def setIn (v : ES hh) (o : Option (hh.tm.Γ hh.tm.k₀)) : ES hh := (v.1, o, v.2.2)

/-- Store a popped output-alphabet symbol. -/
def setOut (v : ES hh) (o : Option (hh.tm.Γ hh.tm.k₁)) : ES hh := (v.1, v.2.1, o)

/-- A default input symbol (used only on unreachable branches). -/
def dIn : hh.tm.Γ hh.tm.k₀ := hh.inputAlphabet.invFun false

/-- The buffered input symbol. -/
def getIn (v : ES hh) : hh.tm.Γ hh.tm.k₀ := v.2.1.getD (dIn hh)

/-- Do the two buffered symbols decode to the same bit? -/
noncomputable def bufEq (v : ES hh) : Bool :=
  decide (hh.inputAlphabet (v.2.1.getD (dIn hh)) = hh.outputAlphabet (v.2.2.getD (hh.outputAlphabet.invFun false)))

open TM2.Stmt

/-- Lift a statement of the machine for \`h\`; its \`halt\` jumps to the reversal phase. -/
def liftH : Stmt hh.tm.Γ hh.tm.Λ hh.tm.σ → Stmt (EΓ hh) (EL hh) (ES hh)
  | Stmt.push k a q => Stmt.push (Sum.inl k) (fun v => a v.1) (liftH q)
  | Stmt.peek k a q => Stmt.peek (Sum.inl k) (fun v o => (a v.1 o, v.2)) (liftH q)
  | Stmt.pop k a q => Stmt.pop (Sum.inl k) (fun v o => (a v.1 o, v.2)) (liftH q)
  | Stmt.load a q => Stmt.load (fun v => (a v.1, v.2)) (liftH q)
  | Stmt.branch a q₁ q₂ => Stmt.branch (fun v => a v.1) (liftH q₁) (liftH q₂)
  | Stmt.goto l => Stmt.goto fun v => EL.runH (l v.1)
  | Stmt.halt => Stmt.goto fun _ => EL.revPop

/-- The program of the self-equality machine. -/
noncomputable def selfEqProg : EL hh → Stmt (EΓ hh) (EL hh) (ES hh)
  | EL.dupPop => pop (kIn hh) (setIn hh)
      (branch (fun v => v.2.1.isSome) (goto fun _ => EL.dupPush) (goto fun _ => EL.restorePop))
  | EL.dupPush => push (kSaved hh) (getIn hh) (push (kAux hh) (getIn hh) (goto fun _ => EL.dupPop))
  | EL.restorePop => pop (kAux hh) (setIn hh)
      (branch (fun v => v.2.1.isSome) (goto fun _ => EL.restorePush) (goto fun _ => EL.startH))
  | EL.restorePush => push (kIn hh) (getIn hh) (goto fun _ => EL.restorePop)
  | EL.startH => load (fun _ => esInit hh) (goto fun _ => EL.runH hh.tm.main)
  | EL.runH l => liftH hh (hh.tm.m l)
  | EL.revPop => pop (kSaved hh) (setIn hh)
      (branch (fun v => v.2.1.isSome) (goto fun _ => EL.revPush) (goto fun _ => EL.cmpA))
  | EL.revPush => push (kAux hh) (getIn hh) (goto fun _ => EL.revPop)
  | EL.cmpA => pop (kAux hh) (setIn hh)
      (branch (fun v => v.2.1.isSome) (goto fun _ => EL.cmpB) (goto fun _ => EL.checkOut))
  | EL.cmpB => pop (kOut hh) (setOut hh)
      (branch (fun v => v.2.2.isSome)
        (branch (bufEq hh) (goto fun _ => EL.cmpA) (goto fun _ => EL.drainOut))
        (goto fun _ => EL.drainAux))
  | EL.checkOut => pop (kOut hh) (setOut hh)
      (branch (fun v => v.2.2.isSome) (goto fun _ => EL.drainOut) (goto fun _ => EL.writeT))
  | EL.drainOut => pop (kOut hh) (setOut hh)
      (branch (fun v => v.2.2.isSome) (goto fun _ => EL.drainOut) (goto fun _ => EL.drainAux))
  | EL.drainAux => pop (kAux hh) (setIn hh)
      (branch (fun v => v.2.1.isSome) (goto fun _ => EL.drainAux) (goto fun _ => EL.writeF))
  | EL.writeT => push (kAns hh) (fun _ => true) (goto fun _ => EL.fin)
  | EL.writeF => push (kAns hh) (fun _ => false) (goto fun _ => EL.fin)
  | EL.fin => load (fun _ => esInit hh) halt

/-- The self-equality machine. -/
noncomputable def selfEqMachine : FinTM2 where
  K := EK hh
  k₀ := kIn hh
  k₁ := kAns hh
  Γ := EΓ hh
  Λ := EL hh
  ΛFin := inferInstance
  main := EL.dupPop
  σ := ES hh
  initialState := esInit hh
  Γk₀Fin := hh.tm.Γk₀Fin
  m := selfEqProg hh

/-! ### Stacks -/

/-- The stacks of the self-equality machine. -/
def stkE (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    ∀ k, List (EΓ hh k)
  | Sum.inl k => S k
  | Sum.inr (Sum.inl _) => Sv
  | Sum.inr (Sum.inr (Sum.inl _)) => A
  | Sum.inr (Sum.inr (Sum.inr _)) => O

/-- A configuration of the self-equality machine. -/
def cfgE (l : Option (EL hh)) (v : ES hh) (S : ∀ k, List (hh.tm.Γ k))
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.Cfg (EΓ hh) (EL hh) (ES hh) := ⟨l, v, stkE hh S Sv A O⟩

lemma stkE_h (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool)
    (k : hh.tm.K) : stkE hh S Sv A O (Sum.inl k) = S k := rfl
lemma stkE_saved (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    stkE hh S Sv A O (kSaved hh) = Sv := rfl
lemma stkE_aux (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    stkE hh S Sv A O (kAux hh) = A := rfl
lemma stkE_ans (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    stkE hh S Sv A O (kAns hh) = O := rfl

lemma update_stkE_h (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool)
    (k : hh.tm.K) (L : List (hh.tm.Γ k)) :
    Function.update (stkE hh S Sv A O) (Sum.inl k) L = stkE hh (Function.update S k L) Sv A O := by
  funext x
  rcases x with k' | u | u | u
  · by_cases hk : k' = k
    · subst hk; simp [stkE]
    · have : (Sum.inl k' : EK hh) ≠ Sum.inl k := by simpa using hk
      rw [Function.update_of_ne this]
      simp [stkE, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma update_stkE_saved (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) (L : List (hh.tm.Γ hh.tm.k₀)) :
    Function.update (stkE hh S Sv A O) (kSaved hh) L = stkE hh S L A O := by
  funext x
  rcases x with k' | u | u | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [stkE, kSaved]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma update_stkE_aux (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) (L : List (hh.tm.Γ hh.tm.k₀)) :
    Function.update (stkE hh S Sv A O) (kAux hh) L = stkE hh S Sv L O := by
  funext x
  rcases x with k' | u | u | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [stkE, kAux]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma update_stkE_ans (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) (L : List Bool) :
    Function.update (stkE hh S Sv A O) (kAns hh) L = stkE hh S Sv A L := by
  funext x
  rcases x with k' | u | u | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [stkE, kAns]

/-- The initial stacks of \`h\` on input \`L\`. -/
def initSH (L : List (hh.tm.Γ hh.tm.k₀)) : ∀ k, List (hh.tm.Γ k) := stkWith hh.tm.Γ hh.tm.k₀ L

lemma initSH_in (L : List (hh.tm.Γ hh.tm.k₀)) : initSH hh L hh.tm.k₀ = L := stkWith_same _ _ _

lemma update_initSH (L L' : List (hh.tm.Γ hh.tm.k₀)) :
    Function.update (initSH hh L) hh.tm.k₀ L' = initSH hh L' := by
  funext k
  by_cases hk : k = hh.tm.k₀
  · subst hk; rw [Function.update_self]; exact (initSH_in hh L').symm
  · rw [Function.update_of_ne hk]
    exact (stkWith_ne _ _ _ hk).trans (stkWith_ne _ _ _ hk).symm

/-- The halted stacks of \`h\` with output \`L\`, with the output stack replaced by \`L'\`. -/
def haltSH (L' : List (hh.tm.Γ hh.tm.k₁)) : ∀ k, List (hh.tm.Γ k) := stkWith hh.tm.Γ hh.tm.k₁ L'

lemma haltSH_out (L' : List (hh.tm.Γ hh.tm.k₁)) : haltSH hh L' hh.tm.k₁ = L' := stkWith_same _ _ _

lemma update_haltSH (L L' : List (hh.tm.Γ hh.tm.k₁)) :
    Function.update (haltSH hh L) hh.tm.k₁ L' = haltSH hh L' := by
  funext k
  by_cases hk : k = hh.tm.k₁
  · subst hk; rw [Function.update_self]; exact (haltSH_out hh L').symm
  · rw [Function.update_of_ne hk]
    exact (stkWith_ne _ _ _ hk).trans (stkWith_ne _ _ _ hk).symm

lemma selfEqMachine_step : (selfEqMachine hh).step = TM2.step (selfEqProg hh) := rfl

lemma initList_selfEqMachine (L : List (hh.tm.Γ hh.tm.k₀)) :
    initList (selfEqMachine hh) L = cfgE hh (some EL.dupPop) (esInit hh) (initSH hh L) [] [] [] := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext x
  rcases x with k | u | u | u
  · show stkWith (EΓ hh) (Sum.inl hh.tm.k₀) L (Sum.inl k) = stkWith hh.tm.Γ hh.tm.k₀ L k
    by_cases hk : k = hh.tm.k₀
    · subst hk; rw [stkWith_same, stkWith_same]
    · rw [stkWith_ne _ _ _ hk, stkWith_ne _ _ _ (by simpa using hk)]
  · show stkWith (EΓ hh) (Sum.inl hh.tm.k₀) L (Sum.inr (Sum.inl u)) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (EΓ hh) (Sum.inl hh.tm.k₀) L (Sum.inr (Sum.inr (Sum.inl u))) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (EΓ hh) (Sum.inl hh.tm.k₀) L (Sum.inr (Sum.inr (Sum.inr u))) = []
    rw [stkWith_ne _ _ _ (by simp)]

lemma haltList_selfEqMachine (b : Bool) :
    haltList (selfEqMachine hh) [b] = cfgE hh none (esInit hh) (fun _ => []) [] [] [b] := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext x
  rcases x with k | u | u | u
  · show stkWith (EΓ hh) (kAns hh) [b] (Sum.inl k) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (EΓ hh) (kAns hh) [b] (Sum.inr (Sum.inl u)) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (EΓ hh) (kAns hh) [b] (Sum.inr (Sum.inr (Sum.inl u))) = []
    rw [stkWith_ne _ _ _ (by simp)]
  · show stkWith (EΓ hh) (kAns hh) [b] (Sum.inr (Sum.inr (Sum.inr u))) = [b]
    cases u; rw [stkWith_same]

/-! ### One-step lemmas for the auxiliary phases -/

section Phases
variable {h : List Bool → List Bool}
variable (hh : TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool h)

lemma selfEqProg_dupPop : selfEqProg hh EL.dupPop =
    Stmt.pop (kIn hh) (setIn hh)
      (Stmt.branch (fun v => v.2.1.isSome) (Stmt.goto fun _ => EL.dupPush)
        (Stmt.goto fun _ => EL.restorePop)) := rfl

lemma step_dupPop_cons (v : ES hh) (x : hh.tm.Γ hh.tm.k₀) (L Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.dupPop) v (initSH hh (x :: L)) Sv A O) =
      some (cfgE hh (some EL.dupPush) (v.1, some x, v.2.2) (initSH hh L) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_dupPop, stepAux, stkE_h, initSH_in, setIn,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_h, update_initSH]

lemma selfEqProg_dupPush : selfEqProg hh EL.dupPush =
    Stmt.push (kSaved hh) (getIn hh) (Stmt.push (kAux hh) (getIn hh) (Stmt.goto fun _ => EL.dupPop)) :=
  rfl
lemma selfEqProg_restorePop : selfEqProg hh EL.restorePop =
    Stmt.pop (kAux hh) (setIn hh)
      (Stmt.branch (fun v => v.2.1.isSome) (Stmt.goto fun _ => EL.restorePush)
        (Stmt.goto fun _ => EL.startH)) := rfl
lemma selfEqProg_restorePush : selfEqProg hh EL.restorePush =
    Stmt.push (kIn hh) (getIn hh) (Stmt.goto fun _ => EL.restorePop) := rfl
lemma selfEqProg_startH : selfEqProg hh EL.startH =
    Stmt.load (fun _ => esInit hh) (Stmt.goto fun _ => EL.runH hh.tm.main) := rfl
lemma selfEqProg_runH (l : hh.tm.Λ) : selfEqProg hh (EL.runH l) = liftH hh (hh.tm.m l) := rfl
lemma selfEqProg_revPop : selfEqProg hh EL.revPop =
    Stmt.pop (kSaved hh) (setIn hh)
      (Stmt.branch (fun v => v.2.1.isSome) (Stmt.goto fun _ => EL.revPush)
        (Stmt.goto fun _ => EL.cmpA)) := rfl
lemma selfEqProg_revPush : selfEqProg hh EL.revPush =
    Stmt.push (kAux hh) (getIn hh) (Stmt.goto fun _ => EL.revPop) := rfl
lemma selfEqProg_cmpA : selfEqProg hh EL.cmpA =
    Stmt.pop (kAux hh) (setIn hh)
      (Stmt.branch (fun v => v.2.1.isSome) (Stmt.goto fun _ => EL.cmpB)
        (Stmt.goto fun _ => EL.checkOut)) := rfl
lemma selfEqProg_cmpB : selfEqProg hh EL.cmpB =
    Stmt.pop (kOut hh) (setOut hh)
      (Stmt.branch (fun v => v.2.2.isSome)
        (Stmt.branch (bufEq hh) (Stmt.goto fun _ => EL.cmpA) (Stmt.goto fun _ => EL.drainOut))
        (Stmt.goto fun _ => EL.drainAux)) := rfl
lemma selfEqProg_checkOut : selfEqProg hh EL.checkOut =
    Stmt.pop (kOut hh) (setOut hh)
      (Stmt.branch (fun v => v.2.2.isSome) (Stmt.goto fun _ => EL.drainOut)
        (Stmt.goto fun _ => EL.writeT)) := rfl
lemma selfEqProg_drainOut : selfEqProg hh EL.drainOut =
    Stmt.pop (kOut hh) (setOut hh)
      (Stmt.branch (fun v => v.2.2.isSome) (Stmt.goto fun _ => EL.drainOut)
        (Stmt.goto fun _ => EL.drainAux)) := rfl
lemma selfEqProg_drainAux : selfEqProg hh EL.drainAux =
    Stmt.pop (kAux hh) (setIn hh)
      (Stmt.branch (fun v => v.2.1.isSome) (Stmt.goto fun _ => EL.drainAux)
        (Stmt.goto fun _ => EL.writeF)) := rfl
lemma selfEqProg_writeT : selfEqProg hh EL.writeT =
    Stmt.push (kAns hh) (fun _ => true) (Stmt.goto fun _ => EL.fin) := rfl
lemma selfEqProg_writeF : selfEqProg hh EL.writeF =
    Stmt.push (kAns hh) (fun _ => false) (Stmt.goto fun _ => EL.fin) := rfl
lemma selfEqProg_fin : selfEqProg hh EL.fin = Stmt.load (fun _ => esInit hh) Stmt.halt := rfl

lemma step_dupPop_nil (v : ES hh) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.dupPop) v (initSH hh []) Sv A O) =
      some (cfgE hh (some EL.restorePop) (v.1, none, v.2.2) (initSH hh []) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_dupPop, stepAux, stkE_h, initSH_in, setIn,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_h, update_initSH]

lemma step_dupPush (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀) (bo : Option (hh.tm.Γ hh.tm.k₁))
    (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.dupPush) (u, some x, bo) S Sv A O) =
      some (cfgE hh (some EL.dupPop) (u, some x, bo) S (x :: Sv) (x :: A) O) := by
  simp only [cfgE, TM2.step, selfEqProg_dupPush, stepAux, stkE_saved, getIn,
    Option.getD_some]
  rw [update_stkE_saved, update_stkE_aux]
  rfl

lemma step_restorePop_cons (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (x : hh.tm.Γ hh.tm.k₀) (A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.restorePop) v S Sv (x :: A) O) =
      some (cfgE hh (some EL.restorePush) (v.1, some x, v.2.2) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_restorePop, stepAux, stkE_aux, setIn,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_aux]

lemma step_restorePop_nil (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.restorePop) v S Sv [] O) =
      some (cfgE hh (some EL.startH) (v.1, none, v.2.2) S Sv [] O) := by
  simp only [cfgE, TM2.step, selfEqProg_restorePop, stepAux, stkE_aux, setIn,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_aux]

lemma step_restorePush (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀) (bo : Option (hh.tm.Γ hh.tm.k₁))
    (L Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.restorePush) (u, some x, bo) (initSH hh L) Sv A O) =
      some (cfgE hh (some EL.restorePop) (u, some x, bo) (initSH hh (x :: L)) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_restorePush, stepAux, stkE_h, initSH_in, getIn,
    Option.getD_some]
  rw [update_stkE_h, update_initSH]

lemma step_startH (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.startH) v S Sv A O) =
      some (cfgE hh (some (EL.runH hh.tm.main)) (esInit hh) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_startH, stepAux]

lemma step_revPop_cons (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (x : hh.tm.Γ hh.tm.k₀)
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.revPop) v S (x :: Sv) A O) =
      some (cfgE hh (some EL.revPush) (v.1, some x, v.2.2) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_revPop, stepAux, stkE_saved, setIn,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_saved]

lemma step_revPop_nil (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.revPop) v S [] A O) =
      some (cfgE hh (some EL.cmpA) (v.1, none, v.2.2) S [] A O) := by
  simp only [cfgE, TM2.step, selfEqProg_revPop, stepAux, stkE_saved, setIn,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_saved]

lemma step_revPush (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀) (bo : Option (hh.tm.Γ hh.tm.k₁))
    (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.revPush) (u, some x, bo) S Sv A O) =
      some (cfgE hh (some EL.revPop) (u, some x, bo) S Sv (x :: A) O) := by
  simp only [cfgE, TM2.step, selfEqProg_revPush, stepAux, stkE_aux, getIn, Option.getD_some]
  rw [update_stkE_aux]

lemma step_cmpA_cons (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (x : hh.tm.Γ hh.tm.k₀) (A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.cmpA) v S Sv (x :: A) O) =
      some (cfgE hh (some EL.cmpB) (v.1, some x, v.2.2) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_cmpA, stepAux, stkE_aux, setIn,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_aux]

lemma step_cmpA_nil (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.cmpA) v S Sv [] O) =
      some (cfgE hh (some EL.checkOut) (v.1, none, v.2.2) S Sv [] O) := by
  simp only [cfgE, TM2.step, selfEqProg_cmpA, stepAux, stkE_aux, setIn,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_aux]

lemma step_cmpB_cons_eq (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀)
    (bo : Option (hh.tm.Γ hh.tm.k₁)) (y : hh.tm.Γ hh.tm.k₁)
    (B : List (hh.tm.Γ hh.tm.k₁)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool)
    (heq : hh.inputAlphabet x = hh.outputAlphabet y) :
    TM2.step (selfEqProg hh)
      (cfgE hh (some EL.cmpB) (u, some x, bo) (haltSH hh (y :: B)) Sv A O) =
      some (cfgE hh (some EL.cmpA) (u, some x, some y) (haltSH hh B) Sv A O) := by
  have hb : bufEq hh (u, some x, some y) = true := by
    simp only [bufEq, Option.getD_some]
    exact decide_eq_true heq
  simp only [cfgE, TM2.step, selfEqProg_cmpB, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, hb]
  rw [update_stkE_h, update_haltSH]

lemma step_cmpB_cons_ne (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀)
    (bo : Option (hh.tm.Γ hh.tm.k₁)) (y : hh.tm.Γ hh.tm.k₁)
    (B : List (hh.tm.Γ hh.tm.k₁)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool)
    (heq : hh.inputAlphabet x ≠ hh.outputAlphabet y) :
    TM2.step (selfEqProg hh)
      (cfgE hh (some EL.cmpB) (u, some x, bo) (haltSH hh (y :: B)) Sv A O) =
      some (cfgE hh (some EL.drainOut) (u, some x, some y) (haltSH hh B) Sv A O) := by
  have hb : bufEq hh (u, some x, some y) = false := by
    simp only [bufEq, Option.getD_some]
    exact decide_eq_false heq
  simp only [cfgE, TM2.step, selfEqProg_cmpB, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, hb, cond_false]
  rw [update_stkE_h, update_haltSH]

lemma step_cmpB_nil (u : hh.tm.σ) (x : hh.tm.Γ hh.tm.k₀) (bo : Option (hh.tm.Γ hh.tm.k₁)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.cmpB) (u, some x, bo) (haltSH hh []) Sv A O) =
      some (cfgE hh (some EL.drainAux) (u, some x, none) (haltSH hh []) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_cmpB, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_h, update_haltSH]

lemma step_checkOut_cons (v : ES hh) (y : hh.tm.Γ hh.tm.k₁) (B : List (hh.tm.Γ hh.tm.k₁))
    (Sv : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.checkOut) v (haltSH hh (y :: B)) Sv [] O) =
      some (cfgE hh (some EL.drainOut) (v.1, v.2.1, some y) (haltSH hh B) Sv [] O) := by
  simp only [cfgE, TM2.step, selfEqProg_checkOut, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_h, update_haltSH]

lemma step_checkOut_nil (v : ES hh) (Sv : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.checkOut) v (haltSH hh []) Sv [] O) =
      some (cfgE hh (some EL.writeT) (v.1, v.2.1, none) (haltSH hh []) Sv [] O) := by
  simp only [cfgE, TM2.step, selfEqProg_checkOut, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_h, update_haltSH]

lemma step_drainOut_cons (v : ES hh) (y : hh.tm.Γ hh.tm.k₁) (B : List (hh.tm.Γ hh.tm.k₁))
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.drainOut) v (haltSH hh (y :: B)) Sv A O) =
      some (cfgE hh (some EL.drainOut) (v.1, v.2.1, some y) (haltSH hh B) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_drainOut, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_h, update_haltSH]

lemma step_drainOut_nil (v : ES hh) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.drainOut) v (haltSH hh []) Sv A O) =
      some (cfgE hh (some EL.drainAux) (v.1, v.2.1, none) (haltSH hh []) Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_drainOut, stepAux, stkE_h, haltSH_out, setOut,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_h, update_haltSH]

lemma step_drainAux_cons (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (x : hh.tm.Γ hh.tm.k₀) (A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.drainAux) v S Sv (x :: A) O) =
      some (cfgE hh (some EL.drainAux) (v.1, some x, v.2.2) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_drainAux, stepAux, stkE_aux, setIn,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
  rw [update_stkE_aux]

lemma step_drainAux_nil (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.drainAux) v S Sv [] O) =
      some (cfgE hh (some EL.writeF) (v.1, none, v.2.2) S Sv [] O) := by
  simp only [cfgE, TM2.step, selfEqProg_drainAux, stepAux, stkE_aux, setIn,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [update_stkE_aux]

lemma step_writeT (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.writeT) v S Sv A O) =
      some (cfgE hh (some EL.fin) v S Sv A (true :: O)) := by
  simp only [cfgE, TM2.step, selfEqProg_writeT, stepAux, stkE_ans]
  rw [update_stkE_ans]

lemma step_writeF (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.writeF) v S Sv A O) =
      some (cfgE hh (some EL.fin) v S Sv A (false :: O)) := by
  simp only [cfgE, TM2.step, selfEqProg_writeF, stepAux, stkE_ans]
  rw [update_stkE_ans]

lemma step_fin (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (Sv A : List (hh.tm.Γ hh.tm.k₀))
    (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgE hh (some EL.fin) v S Sv A O) =
      some (cfgE hh none (esInit hh) S Sv A O) := by
  simp only [cfgE, TM2.step, selfEqProg_fin, stepAux]

/-! ### Loops of the auxiliary phases -/

lemma iterate_one_step {σ : Type*} {f : σ → Option σ} {a b : σ} (hstep : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  rw [Function.iterate_one]; exact hstep

/-- Duplication loop: the input is copied (reversed) onto the saved and auxiliary stacks. -/
lemma dup_loop (L : List (hh.tm.Γ hh.tm.k₀)) :
    ∀ (v : ES hh) (Sv A : List (hh.tm.Γ hh.tm.k₀)),
    ∃ N, N ≤ 2 * L.length + 1 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.dupPop) v (initSH hh L) Sv A [])) =
      some (cfgE hh (some EL.restorePop) (v.1, none, v.2.2) (initSH hh [])
        (L.reverse ++ Sv) (L.reverse ++ A) []) := by
  induction L with
  | nil =>
    intro v Sv A
    exact ⟨1, by simp, iterate_one_step (step_dupPop_nil hh v Sv A [])⟩
  | cons x L ih =>
    intro v Sv A
    obtain ⟨N, hN, hrun⟩ := ih (v.1, some x, v.2.2) (x :: Sv) (x :: A)
    refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
    have s₁ := iterate_one_step (step_dupPop_cons hh v x L Sv A [])
    have s₂ := iterate_one_step (step_dupPush hh v.1 x v.2.2 (initSH hh L) Sv A [])
    have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Restoration loop: the auxiliary stack is moved back onto the input stack. -/
lemma restore_loop (A : List (hh.tm.Γ hh.tm.k₀)) :
    ∀ (v : ES hh) (L Sv : List (hh.tm.Γ hh.tm.k₀)),
    ∃ N, N ≤ 2 * A.length + 1 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.restorePop) v (initSH hh L) Sv A [])) =
      some (cfgE hh (some EL.startH) (v.1, none, v.2.2) (initSH hh (A.reverse ++ L)) Sv [] []) := by
  induction A with
  | nil =>
    intro v L Sv
    exact ⟨1, by simp, iterate_one_step (step_restorePop_nil hh v (initSH hh L) Sv [])⟩
  | cons x A ih =>
    intro v L Sv
    obtain ⟨N, hN, hrun⟩ := ih (v.1, some x, v.2.2) (x :: L) Sv
    refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
    have s₁ := iterate_one_step (step_restorePop_cons hh v (initSH hh L) Sv x A [])
    have s₂ := iterate_one_step (step_restorePush hh v.1 x v.2.2 L Sv A [])
    have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Reversal loop: the saved copy is reversed onto the auxiliary stack. -/
lemma rev_loop (Sv : List (hh.tm.Γ hh.tm.k₀)) :
    ∀ (v : ES hh) (S : ∀ k, List (hh.tm.Γ k)) (A : List (hh.tm.Γ hh.tm.k₀)),
    ∃ N, N ≤ 2 * Sv.length + 1 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.revPop) v S Sv A [])) =
      some (cfgE hh (some EL.cmpA) (v.1, none, v.2.2) S [] (Sv.reverse ++ A) []) := by
  induction Sv with
  | nil =>
    intro v S A
    exact ⟨1, by simp, iterate_one_step (step_revPop_nil hh v S A [])⟩
  | cons x Sv ih =>
    intro v S A
    obtain ⟨N, hN, hrun⟩ := ih (v.1, some x, v.2.2) S (x :: A)
    refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
    have s₁ := iterate_one_step (step_revPop_cons hh v S x Sv A [])
    have s₂ := iterate_one_step (step_revPush hh v.1 x v.2.2 S Sv A [])
    have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Draining the output stack of \`h\`. -/
lemma drainOut_loop (B : List (hh.tm.Γ hh.tm.k₁)) :
    ∀ (v : ES hh) (A : List (hh.tm.Γ hh.tm.k₀)),
    ∃ N v', N ≤ B.length + 1 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.drainOut) v (haltSH hh B) [] A [])) =
      some (cfgE hh (some EL.drainAux) v' (haltSH hh []) [] A []) := by
  induction B with
  | nil =>
    intro v A
    exact ⟨1, _, by simp, iterate_one_step (step_drainOut_nil hh v [] A [])⟩
  | cons y B ih =>
    intro v A
    obtain ⟨N, v', hN, hrun⟩ := ih (v.1, v.2.1, some y) A
    refine ⟨N + 1, v', by simp only [List.length_cons]; omega, ?_⟩
    exact iterate_chain _ (iterate_one_step (step_drainOut_cons hh v y B [] A [])) hrun

/-- Draining the auxiliary stack, then writing \`false\` and halting. -/
lemma drainAux_loop (A : List (hh.tm.Γ hh.tm.k₀)) :
    ∀ (v : ES hh),
    ∃ N, N ≤ A.length + 3 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.drainAux) v (haltSH hh []) [] A [])) =
      some (cfgE hh none (esInit hh) (haltSH hh []) [] [] [false]) := by
  induction A with
  | nil =>
    intro v
    refine ⟨3, by simp, ?_⟩
    have s₁ := iterate_one_step (step_drainAux_nil hh v (haltSH hh []) [] [])
    have s₂ := iterate_one_step (step_writeF hh (v.1, none, v.2.2) (haltSH hh []) [] [] [])
    have s₃ := iterate_one_step (step_fin hh (v.1, none, v.2.2) (haltSH hh []) [] [] [false])
    exact iterate_chain _ (iterate_chain _ s₁ s₂) s₃
  | cons x A ih =>
    intro v
    obtain ⟨N, hN, hrun⟩ := ih (v.1, some x, v.2.2)
    refine ⟨N + 1, by simp only [List.length_cons]; omega, ?_⟩
    exact iterate_chain _ (iterate_one_step (step_drainAux_cons hh v (haltSH hh []) [] x A [])) hrun

/-- From \`drainOut\`, the machine ends by writing \`false\`. -/
lemma fail_run (v : ES hh) (B : List (hh.tm.Γ hh.tm.k₁)) (A : List (hh.tm.Γ hh.tm.k₀)) :
    ∃ N, N ≤ A.length + B.length + 4 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.drainOut) v (haltSH hh B) [] A [])) =
      some (cfgE hh none (esInit hh) (haltSH hh []) [] [] [false]) := by
  obtain ⟨N₁, v', hN₁, h₁⟩ := drainOut_loop hh B v A
  obtain ⟨N₂, hN₂, h₂⟩ := drainAux_loop hh A v'
  exact ⟨N₂ + N₁, by omega, iterate_chain _ h₁ h₂⟩

/-- From \`drainAux\` with the output already empty, the machine ends by writing \`false\`. -/
lemma fail_run_aux (v : ES hh) (A : List (hh.tm.Γ hh.tm.k₀)) :
    ∃ N, N ≤ A.length + 3 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.drainAux) v (haltSH hh []) [] A [])) =
      some (cfgE hh none (esInit hh) (haltSH hh []) [] [] [false]) :=
  drainAux_loop hh A v

/-- Writing \`true\` and halting. -/
lemma writeT_run (v : ES hh) :
    (flip bind (TM2.step (selfEqProg hh)))^[2]
      (some (cfgE hh (some EL.writeT) v (haltSH hh []) [] [] [])) =
    some (cfgE hh none (esInit hh) (haltSH hh []) [] [] [true]) := by
  have s₁ := iterate_one_step (step_writeT hh v (haltSH hh []) [] [] [])
  have s₂ := iterate_one_step (step_fin hh v (haltSH hh []) [] [] [true])
  exact iterate_chain _ s₁ s₂

/-- The comparison result: do the two lists decode to the same bit string? -/
noncomputable def cmpRes : List (hh.tm.Γ hh.tm.k₀) → List (hh.tm.Γ hh.tm.k₁) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if hh.inputAlphabet x = hh.outputAlphabet y then cmpRes xs ys else false

lemma cmpRes_eq_decide (A : List (hh.tm.Γ hh.tm.k₀)) (B : List (hh.tm.Γ hh.tm.k₁)) :
    cmpRes hh A B = decide (A.map hh.inputAlphabet = B.map hh.outputAlphabet) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [cmpRes]
    | cons y ys => simp [cmpRes]
  | cons x xs ih =>
    cases B with
    | nil => simp [cmpRes]
    | cons y ys =>
      simp only [cmpRes, List.map_cons]
      by_cases heq : hh.inputAlphabet x = hh.outputAlphabet y
      · rw [if_pos heq, ih]
        by_cases hrest : xs.map hh.inputAlphabet = ys.map hh.outputAlphabet
        · rw [decide_eq_true hrest, decide_eq_true (by rw [heq, hrest])]
        · rw [decide_eq_false hrest, decide_eq_false]
          intro hc
          exact hrest (List.cons.inj hc).2
      · rw [if_neg heq]
        symm
        rw [decide_eq_false]
        intro hc
        exact heq (List.cons.inj hc).1

/-- The comparison phase writes \`cmpRes A B\` and halts. -/
lemma cmp_loop (A : List (hh.tm.Γ hh.tm.k₀)) :
    ∀ (B : List (hh.tm.Γ hh.tm.k₁)) (v : ES hh),
    ∃ N, N ≤ 2 * (A.length + B.length) + 6 ∧
      (flip bind (TM2.step (selfEqProg hh)))^[N]
        (some (cfgE hh (some EL.cmpA) v (haltSH hh B) [] A [])) =
      some (cfgE hh none (esInit hh) (haltSH hh []) [] [] [cmpRes hh A B]) := by
  induction A with
  | nil =>
    intro B v
    cases B with
    | nil =>
      refine ⟨4, by simp, ?_⟩
      have s₁ := iterate_one_step (step_cmpA_nil hh v (haltSH hh []) [] [])
      have s₂ := iterate_one_step (step_checkOut_nil hh (v.1, none, v.2.2) [] [])
      have := iterate_chain _ (iterate_chain _ s₁ s₂) (writeT_run hh _)
      simpa [cmpRes] using this
    | cons y B =>
      obtain ⟨N, hN, hrun⟩ := fail_run hh (v.1, none, some y) B []
      refine ⟨N + 2, by simp only [List.length_cons, List.length_nil]; simp_all only [List.length_nil]; omega, ?_⟩
      have s₁ := iterate_one_step (step_cmpA_nil hh v (haltSH hh (y :: B)) [] [])
      have s₂ := iterate_one_step (step_checkOut_cons hh (v.1, none, v.2.2) y B [] [])
      have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
      simpa [cmpRes] using this
  | cons x A ih =>
    intro B v
    cases B with
    | nil =>
      obtain ⟨N, hN, hrun⟩ := fail_run_aux hh (v.1, some x, none) A
      refine ⟨N + 2, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
      have s₁ := iterate_one_step (step_cmpA_cons hh v (haltSH hh []) [] x A [])
      have s₂ := iterate_one_step (step_cmpB_nil hh v.1 x v.2.2 [] A [])
      have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
      simpa [cmpRes] using this
    | cons y B =>
      by_cases heq : hh.inputAlphabet x = hh.outputAlphabet y
      · obtain ⟨N, hN, hrun⟩ := ih B (v.1, some x, some y)
        refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
        have s₁ := iterate_one_step (step_cmpA_cons hh v (haltSH hh (y :: B)) [] x A [])
        have s₂ := iterate_one_step (step_cmpB_cons_eq hh v.1 x v.2.2 y B [] A [] heq)
        have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
        simpa [cmpRes, heq] using this
      · obtain ⟨N, hN, hrun⟩ := fail_run hh (v.1, some x, some y) B A
        refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
        have s₁ := iterate_one_step (step_cmpA_cons hh v (haltSH hh (y :: B)) [] x A [])
        have s₂ := iterate_one_step (step_cmpB_cons_ne hh v.1 x v.2.2 y B [] A [] heq)
        have := iterate_chain _ (iterate_chain _ s₁ s₂) hrun
        simpa [cmpRes, heq] using this

/-! ### Simulating the machine for \`h\` -/

/-- One macro-step of a lifted statement of \`h\`. -/
lemma stepAux_liftH (q : Stmt hh.tm.Γ hh.tm.Λ hh.tm.σ) (v : hh.tm.σ)
    (bi : Option (hh.tm.Γ hh.tm.k₀)) (bo : Option (hh.tm.Γ hh.tm.k₁)) (S : ∀ k, List (hh.tm.Γ k))
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    stepAux (liftH hh q) (v, bi, bo) (stkE hh S Sv A O) =
      (let d := stepAux q v S
       cfgE hh (match d.l with | some l => some (EL.runH l) | none => some EL.revPop)
         (d.var, bi, bo) d.stk Sv A O) := by
  induction q generalizing v S with
  | push k a q ih =>
    simp only [liftH, stepAux, stkE_h, update_stkE_h]
    rw [ih]
  | peek k a q ih =>
    simp only [liftH, stepAux, stkE_h]
    rw [ih]
  | pop k a q ih =>
    simp only [liftH, stepAux, stkE_h, update_stkE_h]
    rw [ih]
  | load a q ih =>
    simp only [liftH, stepAux]
    rw [ih]
  | branch a q₁ q₂ ih₁ ih₂ =>
    simp only [liftH, stepAux]
    cases hb : a v
    · simp only [cond_false]
      exact ih₂ v S
    · simp only [cond_true]
      exact ih₁ v S
  | goto l =>
    simp only [liftH, stepAux]
    rfl
  | halt =>
    simp only [liftH, stepAux]
    rfl

/-- Configuration of the self-equality machine while \`h\` is at configuration \`d\`, with the saved
copy \`Sv\` of the (reversed) input, auxiliary stack \`A\` and answer stack \`O\`. -/
def cfgH (d : TM2.Cfg hh.tm.Γ hh.tm.Λ hh.tm.σ) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.Cfg (EΓ hh) (EL hh) (ES hh) :=
  cfgE hh (match d.l with | some l => some (EL.runH l) | none => some EL.revPop)
    (d.var, none, none) d.stk Sv A O

lemma step_cfgH (d : TM2.Cfg hh.tm.Γ hh.tm.Λ hh.tm.σ) (hd : d.l ≠ none)
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    TM2.step (selfEqProg hh) (cfgH hh d Sv A O) =
      some (cfgH hh ((TM2.step hh.tm.m d).getD d) Sv A O) := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => exact absurd rfl hd
  | some l =>
    simp only [cfgH, cfgE, TM2.step, selfEqProg_runH]
    rw [stepAux_liftH]
    rfl

/-- The self-equality machine follows \`h\` step by step until \`h\` halts. -/
lemma iterate_cfgH (n : ℕ) (d d' : TM2.Cfg hh.tm.Γ hh.tm.Λ hh.tm.σ)
    (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool)
    (hrun : (flip bind (TM2.step hh.tm.m))^[n] (some d) = some d') :
    (flip bind (TM2.step (selfEqProg hh)))^[n] (some (cfgH hh d Sv A O)) =
      some (cfgH hh d' Sv A O) := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hrun ⊢
    rw [hrun]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hrun ⊢
    have hd : d.l ≠ none := by
      intro hl
      have hs : TM2.step hh.tm.m d = none := by
        obtain ⟨l, v, S⟩ := d
        simp only at hl
        subst hl
        rfl
      have e : (flip bind (TM2.step hh.tm.m)) (some d) = none := hs
      rw [e, iterate_bind_none] at hrun
      cases hrun
    have e1 : (flip bind (TM2.step hh.tm.m)) (some d) = TM2.step hh.tm.m d := rfl
    have e2 : (flip bind (TM2.step (selfEqProg hh))) (some (cfgH hh d Sv A O)) =
        TM2.step (selfEqProg hh) (cfgH hh d Sv A O) := rfl
    rw [e1] at hrun
    rw [e2, step_cfgH hh d hd]
    cases hs : TM2.step hh.tm.m d with
    | none =>
      rw [hs, iterate_bind_none] at hrun
      cases hrun
    | some dm =>
      rw [hs] at hrun
      simp only [Option.getD_some]
      exact ih dm hrun

lemma haltList_eq_haltSH (L : List (hh.tm.Γ hh.tm.k₁)) : (haltList hh.tm L).stk = haltSH hh L := rfl

lemma cfgH_haltList (L : List (hh.tm.Γ hh.tm.k₁)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    cfgH hh (haltList hh.tm L) Sv A O =
      cfgE hh (some EL.revPop) (hh.tm.initialState, none, none) (haltSH hh L) Sv A O := rfl

lemma cfgH_initList (L : List (hh.tm.Γ hh.tm.k₀)) (Sv A : List (hh.tm.Γ hh.tm.k₀)) (O : List Bool) :
    cfgH hh (initList hh.tm L) Sv A O =
      cfgE hh (some (EL.runH hh.tm.main)) (hh.tm.initialState, none, none) (initSH hh L) Sv A O := rfl

/-! ### The whole run -/

/-- The whole run of the self-equality machine, given a run of \`h\`. -/
lemma selfEq_run (w : List Bool) (Lout : List (hh.tm.Γ hh.tm.k₁)) (n₁ : ℕ)
    (hr : (flip bind hh.tm.step)^[n₁]
      (some (initList hh.tm (List.map hh.inputAlphabet.invFun w))) = some (haltList hh.tm Lout)) :
    ∃ N, N ≤ (2 * w.length + 1) + (2 * w.length + 1) + 1 + n₁ + (2 * w.length + 1) +
        (2 * (w.length + Lout.length) + 6) ∧
      (flip bind (selfEqMachine hh).step)^[N]
        (some (initList (selfEqMachine hh) (List.map hh.inputAlphabet.invFun w))) =
      some (haltList (selfEqMachine hh)
        [cmpRes hh (List.map hh.inputAlphabet.invFun w) Lout]) := by
  set L := List.map hh.inputAlphabet.invFun w with hL
  have hlen : L.length = w.length := by simp [hL]
  have hstep : hh.tm.step = TM2.step hh.tm.m := rfl
  rw [hstep] at hr
  obtain ⟨Nd, hNd, hd⟩ := dup_loop hh L (esInit hh) [] []
  obtain ⟨Nr, hNr, hrest⟩ := restore_loop hh L.reverse ((esInit hh).1, none, (esInit hh).2.2) []
    (L.reverse ++ [])
  have hstart := iterate_one_step (step_startH hh ((esInit hh).1, none, (esInit hh).2.2)
    (initSH hh (L.reverse.reverse ++ [])) (L.reverse ++ []) [] [])
  have hsim := iterate_cfgH hh n₁ _ _ (L.reverse ++ []) [] [] hr
  rw [cfgH_initList, cfgH_haltList] at hsim
  obtain ⟨Nv, hNv, hrev⟩ := rev_loop hh (L.reverse ++ []) (hh.tm.initialState, none, none)
    (haltSH hh Lout) []
  obtain ⟨Nc, hNc, hcmp⟩ := cmp_loop hh ((L.reverse ++ []).reverse ++ []) Lout
    (hh.tm.initialState, none, none)
  refine ⟨Nc + (Nv + (n₁ + (1 + (Nr + Nd)))), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil,
      hlen] at hNd hNr hNv hNc
    omega
  · rw [selfEqMachine_step, initList_selfEqMachine, haltList_selfEqMachine]
    simp only [List.reverse_reverse, List.append_nil] at hd hrest hstart hsim hrev hcmp ⊢
    have e1 : haltSH hh ([] : List (hh.tm.Γ hh.tm.k₁)) = fun _ => [] := by
      funext k
      by_cases hk : k = hh.tm.k₁
      · subst hk; exact haltSH_out hh []
      · exact stkWith_ne _ _ _ hk
    rw [e1] at hcmp
    exact iterate_chain _ (iterate_chain _ (iterate_chain _ (iterate_chain _
      (iterate_chain _ hd hrest) hstart) hsim) hrev) hcmp

lemma cmpRes_output (w : List Bool) :
    cmpRes hh (List.map hh.inputAlphabet.invFun w)
      (List.map hh.outputAlphabet.invFun (h w)) = decide (h w = w) := by
  rw [cmpRes_eq_decide]
  have h₁ : (List.map hh.inputAlphabet.invFun w).map hh.inputAlphabet = w := by
    rw [List.map_map]
    simp
  have h₂ : (List.map hh.outputAlphabet.invFun (h w)).map hh.outputAlphabet = h w := by
    rw [List.map_map]
    simp
  rw [h₁, h₂]
  by_cases hw : h w = w
  · rw [decide_eq_true hw, decide_eq_true hw.symm]
  · rw [decide_eq_false hw, decide_eq_false (fun hh' => hw hh'.symm)]

/-- Time polynomial of the self-equality machine. -/
noncomputable def selfEqTimePoly : Polynomial ℕ :=
  Polynomial.C 9 * Polynomial.X + Polynomial.C 10 + hh.time +
    Polynomial.C 2 * outputBoundPoly hh.tm hh.time

lemma selfEqTimePoly_eval (n : ℕ) :
    (selfEqTimePoly hh).eval n =
      9 * n + 10 + hh.time.eval n + 2 * (n + finTM2MaxPushes hh.tm * hh.time.eval n) := by
  simp [selfEqTimePoly, outputBoundPoly]

/-- **The duplicate-and-compare gadget for one polynomial-time \`h\`.** -/
noncomputable def selfEqComputerOfH :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun w => decide (h w = w)) where
  tm := selfEqMachine hh
  inputAlphabet := hh.inputAlphabet
  outputAlphabet := Equiv.refl Bool
  time := selfEqTimePoly hh
  outputsFun w := by
    let n₁ := (hh.outputsFun w).steps
    have hr := (hh.outputsFun w).evals_in_steps
    have hn₁ := (hh.outputsFun w).steps_le_m
    simp only [Option.map_some] at hr
    have hex := selfEq_run hh w _ n₁ hr
    let N := hex.choose
    have hN := hex.choose_spec.1
    have hrun := hex.choose_spec.2
    refine ⟨⟨N, ?_⟩, ?_⟩
    · simp only [Option.map_some]
      show _ = some (haltList (selfEqMachine hh) [decide (h w = w)])
      rw [← cmpRes_output hh w]
      exact hrun
    · have hlen : (List.map hh.outputAlphabet.invFun (h w)).length ≤
          w.length + finTM2MaxPushes hh.tm * hh.time.eval w.length := by
        have hb := finTM2_evalsToInTime_length_le hh.tm _ _ _ (hh.outputsFun w) hh.tm.k₁
        have hi : ((initList hh.tm (List.map hh.inputAlphabet.invFun
            (LiuPass.finEncodingListBool.encode w))).stk hh.tm.k₁).length ≤ w.length := by
          rw [initList_stk]
          by_cases hk : hh.tm.k₁ = hh.tm.k₀
          · rw [hk, stkWith_same, List.length_map]
            simp [LiuPass.finEncodingListBool]
          · rw [stkWith_ne _ _ _ hk]
            simp
        have ho : ((haltList hh.tm (List.map hh.outputAlphabet.invFun
            (LiuPass.finEncodingListBool.encode (h w)))).stk hh.tm.k₁).length =
            (List.map hh.outputAlphabet.invFun (h w)).length := by
          rw [haltList_stk, stkWith_same]
          simp [LiuPass.finEncodingListBool]
        rw [ho] at hb
        have hm : finTM2MaxPushes hh.tm * n₁ ≤ finTM2MaxPushes hh.tm * hh.time.eval w.length := by
          apply Nat.mul_le_mul_left
          simpa [LiuPass.finEncodingListBool] using hn₁
        have hin : (LiuPass.finEncodingListBool.encode w).length = w.length := rfl
        rw [hin] at hb
        omega
      have hin : (LiuPass.finEncodingListBool.encode w).length = w.length := rfl
      rw [hin, selfEqTimePoly_eval]
      show N ≤ _
      have hN' := hN
      simp only [LiuPass.finEncodingListBool, id_eq] at hN' hlen hn₁ ⊢
      set m := (List.map hh.outputAlphabet.invFun (h w)).length
      omega

end Phases

/-- **The named hypothesis \`PolyTimeSelfEq\` of \`TM2Hyp.lean\` is a theorem.** -/
theorem polyTimeSelfEq : PolyTimeSelfEq := by
  intro h hh
  obtain ⟨hh⟩ := hh
  exact ⟨selfEqComputerOfH hh⟩

/-- \`D y := decide (G (f y) = y)\` is polynomial-time computable (unconditional). -/
theorem distinguisher_is_polytime_uncond (G f : List Bool → List Bool)
    (hG : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool G))
    (hf : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool f)) :
    Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool
      (fun y => decide (G (f y) = y))) :=
  distinguisher_is_polytime polyTimeComp polyTimeSelfEq G f hG hf

#print axioms selfEqComputerOfH
#print axioms polyTimeSelfEq
#print axioms distinguisher_is_polytime_uncond




end SelfEq

/-! ### The unconditional PRG distinguisher reduction -/

/-- **End-to-end reduction, unconditional.** \`full_prg_distinguisher_reduction\` with both named
hypotheses discharged by \`polyTimeComp\` and \`polyTimeSelfEq\`. -/
theorem full_prg_distinguisher_reduction_uncond
    {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m)
    {G_tm f_tm : List Bool → List Bool} {G_bits : Bits n → Bits m} {f_bits : Bits m → Bits n}
    (hGi : ImplementsOnBits Cₙ Cₘ G_tm G_bits) (hfi : ImplementsOnBits Cₘ Cₙ f_tm f_bits)
    (hG_poly : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool G_tm))
    (hf_poly : Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool
      LiuPass.finEncodingListBool f_tm))
    (ε : ℚ)
    (h_img_succ : ε ≤
      ((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
        (2 ^ n : ℚ)) :
    ∃ D : List Bool → Bool,
      Nonempty (TM2ComputableInPolyTime LiuPass.finEncodingListBool finEncodingBoolBool D) ∧
      (∀ y : Bits m, D (Cₘ.encode y) = true ↔ G_bits (f_bits y) = y) ∧
      ε - (2 ^ n : ℚ) / (2 ^ m : ℚ) ≤
        (((Finset.univ.filter (fun x : Bits n => G_bits (f_bits (G_bits x)) = G_bits x)).card : ℚ) /
          (2 ^ n : ℚ)) -
        (((Finset.univ.filter (fun y : Bits m => G_bits (f_bits y) = y)).card : ℚ) /
          (2 ^ m : ℚ)) :=
  full_prg_distinguisher_reduction polyTimeComp polyTimeSelfEq Cₙ Cₘ hGi hfi hG_poly hf_poly ε
    h_img_succ

/-! ### Bit-string combinators

Two stacks of bits: \`false\` (the input stack) and \`true\` (auxiliary). Labels:
* \`(0 : Fin 8)\`/`(1 : Fin 8)`: erase the input;
* \`(2 : Fin 8)\`: push \`pre₁\`;
* \`(3 : Fin 8)\`/`(4 : Fin 8)`: move the input stack onto the auxiliary stack (reversing);
* \`(5 : Fin 8)\`: push \`pre₂\`;
* \`(6 : Fin 8)\`/`(7 : Fin 8)`: move the auxiliary stack back onto the input stack (reversing). -/

/-- Push a list of bits onto stack \`k\`, then continue with \`q\`. -/
def pushListStmt (k : Bool) : List Bool → TM2.Stmt (fun _ : Bool => Bool) (Fin 8) (Option Bool) →
    TM2.Stmt (fun _ : Bool => Bool) (Fin 8) (Option Bool)
  | [], q => q
  | b :: rest, q => TM2.Stmt.push k (fun _ => b) (pushListStmt k rest q)

/-- The combinator machine. -/
def combTM (erase : Bool) (pre₁ : List Bool) (move : Bool) (pre₂ : List Bool) : FinTM2 where
  K := Bool
  kDecidableEq := inferInstance
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Fin 8
  main := if erase then (0 : Fin 8) else (2 : Fin 8)
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m l :=
    match l.val with
    | (0 : Fin 8) => TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (0 : Fin 8)) (TM2.Stmt.goto fun _ => (2 : Fin 8)))
    | (2 : Fin 8) => pushListStmt false pre₁
        (if move then TM2.Stmt.goto fun _ => (3 : Fin 8) else TM2.Stmt.halt)
    | (3 : Fin 8) => TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (4 : Fin 8)) (TM2.Stmt.goto fun _ => (5 : Fin 8)))
    | (4 : Fin 8) => TM2.Stmt.push true (fun v => v.getD false) (TM2.Stmt.goto fun _ => (3 : Fin 8))
    | (5 : Fin 8) => pushListStmt true pre₂ (TM2.Stmt.goto fun _ => (6 : Fin 8))
    | (6 : Fin 8) => TM2.Stmt.pop true (fun _ o => o)
        (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (7 : Fin 8)) (TM2.Stmt.goto fun _ => (1 : Fin 8)))
    | (7 : Fin 8) => TM2.Stmt.push false (fun v => v.getD false) (TM2.Stmt.goto fun _ => (6 : Fin 8))
    | _ => TM2.Stmt.load (fun _ => none) TM2.Stmt.halt

/-- Stacks of the combinator machine. -/
def stkB (M A : List Bool) : ∀ _ : Bool, List Bool
  | false => M
  | true => A

lemma stkB_false (M A : List Bool) : stkB M A false = M := rfl
lemma stkB_true (M A : List Bool) : stkB M A true = A := rfl

lemma update_stkB_false (M A L : List Bool) : Function.update (stkB M A) false L = stkB L A := by
  funext k; cases k <;> simp [stkB]

lemma update_stkB_true (M A L : List Bool) : Function.update (stkB M A) true L = stkB M L := by
  funext k; cases k <;> simp [stkB]

/-- A configuration of the combinator machine. -/
def cfgB (l : Option (Fin 8)) (v : Option Bool) (M A : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) (Fin 8) (Option Bool) := ⟨l, v, stkB M A⟩

lemma initList_combTM (erase : Bool) (pre₁ : List Bool) (move : Bool) (pre₂ : List Bool)
    (w : List Bool) :
    initList (combTM erase pre₁ move pre₂) w = cfgB (some (if erase then (0 : Fin 8) else (2 : Fin 8))) none w [] := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k
  · rfl
  · rfl

lemma haltList_combTM (erase : Bool) (pre₁ : List Bool) (move : Bool) (pre₂ : List Bool)
    (w : List Bool) :
    haltList (combTM erase pre₁ move pre₂) w = cfgB none none w [] := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k
  · rfl
  · rfl

variable (erase : Bool) (pre₁ : List Bool) (move : Bool) (pre₂ : List Bool)

lemma combTM_step : (combTM erase pre₁ move pre₂).step =
    TM2.step (combTM erase pre₁ move pre₂).m := rfl

lemma comb_m0 : (combTM erase pre₁ move pre₂).m (0 : Fin 8) = TM2.Stmt.pop false (fun _ o => o)
    (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (0 : Fin 8)) (TM2.Stmt.goto fun _ => (2 : Fin 8))) := rfl
lemma comb_m3 : (combTM erase pre₁ move pre₂).m (3 : Fin 8) = TM2.Stmt.pop false (fun _ o => o)
    (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (4 : Fin 8)) (TM2.Stmt.goto fun _ => (5 : Fin 8))) := rfl
lemma comb_m4 : (combTM erase pre₁ move pre₂).m (4 : Fin 8) =
    TM2.Stmt.push true (fun v => v.getD false) (TM2.Stmt.goto fun _ => (3 : Fin 8)) := rfl
lemma comb_m6 : (combTM erase pre₁ move pre₂).m (6 : Fin 8) = TM2.Stmt.pop true (fun _ o => o)
    (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (7 : Fin 8)) (TM2.Stmt.goto fun _ => (1 : Fin 8))) := rfl
lemma comb_m7 : (combTM erase pre₁ move pre₂).m (7 : Fin 8) =
    TM2.Stmt.push false (fun v => v.getD false) (TM2.Stmt.goto fun _ => (6 : Fin 8)) := rfl
lemma comb_m1 : (combTM erase pre₁ move pre₂).m (1 : Fin 8) =
    TM2.Stmt.load (fun _ => none) TM2.Stmt.halt := rfl
lemma comb_m2 : (combTM erase pre₁ move pre₂).m (2 : Fin 8) = pushListStmt false pre₁
    (if move then TM2.Stmt.goto fun _ => (3 : Fin 8) else TM2.Stmt.halt) := rfl
lemma comb_m5 : (combTM erase pre₁ move pre₂).m (5 : Fin 8) =
    pushListStmt true pre₂ (TM2.Stmt.goto fun _ => (6 : Fin 8)) := rfl

lemma step_erase_cons (v : Option Bool) (b : Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (0 : Fin 8)) v (b :: M) A) =
      some (cfgB (some (0 : Fin 8)) (some b) M A) := by
  simp only [cfgB, TM2.step, comb_m0, stepAux, stkB_false, List.head?_cons, List.tail_cons,
    Option.isSome_some, cond_true]
  rw [update_stkB_false]

lemma step_erase_nil (v : Option Bool) (A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (0 : Fin 8)) v [] A) =
      some (cfgB (some (2 : Fin 8)) none [] A) := by
  simp only [cfgB, TM2.step, comb_m0, stepAux, stkB_false, List.head?_nil, List.tail_nil,
    Option.isSome_none, cond_false]
  rw [update_stkB_false]

lemma stepAux_pushList (k : Bool) (l : List Bool) (q : TM2.Stmt (fun _ : Bool => Bool) (Fin 8) (Option Bool))
    (v : Option Bool) (S : ∀ _ : Bool, List Bool) :
    stepAux (pushListStmt k l q) v S = stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushListStmt]
  | cons b rest ih =>
    simp only [pushListStmt, stepAux]
    rw [ih]
    congr 1
    funext k'
    by_cases hk : k' = k
    · subst hk
      simp [List.reverse_cons, List.append_assoc]
    · simp [Function.update_of_ne hk]

lemma step_push₁_move (hmove : move = true) (v : Option Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (2 : Fin 8)) v M A) =
      some (cfgB (some (3 : Fin 8)) v (pre₁.reverse ++ M) A) := by
  simp only [cfgB, TM2.step, comb_m2, hmove, if_true]
  rw [stepAux_pushList, update_stkB_false, stkB_false]
  rfl

lemma step_push₁_halt (hmove : move = false) (v : Option Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (2 : Fin 8)) v M A) =
      some (cfgB none v (pre₁.reverse ++ M) A) := by
  simp only [cfgB, TM2.step, comb_m2, hmove, Bool.false_eq_true, if_false]
  rw [stepAux_pushList, update_stkB_false, stkB_false]
  rfl

lemma step_mv1_cons (v : Option Bool) (b : Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (3 : Fin 8)) v (b :: M) A) =
      some (cfgB (some (4 : Fin 8)) (some b) M A) := by
  simp only [cfgB, TM2.step, comb_m3, stepAux, stkB_false, List.head?_cons, List.tail_cons,
    Option.isSome_some, cond_true]
  rw [update_stkB_false]

lemma step_mv1_nil (v : Option Bool) (A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (3 : Fin 8)) v [] A) =
      some (cfgB (some (5 : Fin 8)) none [] A) := by
  simp only [cfgB, TM2.step, comb_m3, stepAux, stkB_false, List.head?_nil, List.tail_nil,
    Option.isSome_none, cond_false]
  rw [update_stkB_false]

lemma step_mv1_push (b : Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (4 : Fin 8)) (some b) M A) =
      some (cfgB (some (3 : Fin 8)) (some b) M (b :: A)) := by
  simp only [cfgB, TM2.step, comb_m4, stepAux, stkB_true, Option.getD_some]
  rw [update_stkB_true]

lemma step_push₂ (v : Option Bool) (M A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (5 : Fin 8)) v M A) =
      some (cfgB (some (6 : Fin 8)) v M (pre₂.reverse ++ A)) := by
  simp only [cfgB, TM2.step, comb_m5]
  rw [stepAux_pushList, update_stkB_true, stkB_true]
  rfl

lemma step_mv2_cons (v : Option Bool) (M : List Bool) (b : Bool) (A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (6 : Fin 8)) v M (b :: A)) =
      some (cfgB (some (7 : Fin 8)) (some b) M A) := by
  simp only [cfgB, TM2.step, comb_m6, stepAux, stkB_true, List.head?_cons, List.tail_cons,
    Option.isSome_some, cond_true]
  rw [update_stkB_true]

lemma step_mv2_nil (v : Option Bool) (M : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (6 : Fin 8)) v M []) =
      some (cfgB (some (1 : Fin 8)) none M []) := by
  simp only [cfgB, TM2.step, comb_m6, stepAux, stkB_true, List.head?_nil, List.tail_nil,
    Option.isSome_none, cond_false]
  rw [update_stkB_true]

lemma step_mv2_push (M : List Bool) (b : Bool) (A : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (7 : Fin 8)) (some b) M A) =
      some (cfgB (some (6 : Fin 8)) (some b) (b :: M) A) := by
  simp only [cfgB, TM2.step, comb_m7, stepAux, stkB_false, Option.getD_some]
  rw [update_stkB_false]

lemma step_end (v : Option Bool) (M : List Bool) :
    TM2.step (combTM erase pre₁ move pre₂).m (cfgB (some (1 : Fin 8)) v M []) =
      some (cfgB none none M []) := by
  simp only [cfgB, TM2.step, comb_m1, stepAux]

/-! ### Runs of the combinator machine -/

lemma erase_loop (M : List Bool) :
    ∀ (v : Option Bool) (A : List Bool), ∃ N, N ≤ M.length + 1 ∧
      (flip bind (combTM erase pre₁ move pre₂).step)^[N] (some (cfgB (some 0) v M A)) =
        some (cfgB (some 2) none [] A) := by
  induction M with
  | nil => intro v A; exact ⟨1, by simp, iterate_one_step (step_erase_nil erase pre₁ move pre₂ v A)⟩
  | cons b M ih =>
    intro v A
    obtain ⟨N, hN, hrun⟩ := ih (some b) A
    refine ⟨N + 1, by simp only [List.length_cons]; omega, ?_⟩
    exact iterate_chain _ (iterate_one_step (step_erase_cons erase pre₁ move pre₂ v b M A)) hrun

lemma mv1_loop (M : List Bool) :
    ∀ (v : Option Bool) (A : List Bool), ∃ N, N ≤ 2 * M.length + 1 ∧
      (flip bind (combTM erase pre₁ move pre₂).step)^[N] (some (cfgB (some 3) v M A)) =
        some (cfgB (some 5) none [] (M.reverse ++ A)) := by
  induction M with
  | nil => intro v A; exact ⟨1, by simp, iterate_one_step (step_mv1_nil erase pre₁ move pre₂ v A)⟩
  | cons b M ih =>
    intro v A
    obtain ⟨N, hN, hrun⟩ := ih (some b) (b :: A)
    refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
    have := iterate_chain _ (iterate_chain _
      (iterate_one_step (step_mv1_cons erase pre₁ move pre₂ v b M A))
      (iterate_one_step (step_mv1_push erase pre₁ move pre₂ b M A))) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

lemma mv2_loop (A : List Bool) :
    ∀ (v : Option Bool) (M : List Bool), ∃ N, N ≤ 2 * A.length + 2 ∧
      (flip bind (combTM erase pre₁ move pre₂).step)^[N] (some (cfgB (some 6) v M A)) =
        some (cfgB none none (A.reverse ++ M) []) := by
  induction A with
  | nil =>
    intro v M
    refine ⟨2, by simp, ?_⟩
    exact iterate_chain _ (iterate_one_step (step_mv2_nil erase pre₁ move pre₂ v M))
      (iterate_one_step (step_end erase pre₁ move pre₂ none M))
  | cons b A ih =>
    intro v M
    obtain ⟨N, hN, hrun⟩ := ih (some b) (b :: M)
    refine ⟨N + 2, by simp only [List.length_cons]; omega, ?_⟩
    have := iterate_chain _ (iterate_chain _
      (iterate_one_step (step_mv2_cons erase pre₁ move pre₂ v M b A))
      (iterate_one_step (step_mv2_push erase pre₁ move pre₂ M b A))) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Whole run without erasing, with the move phase: output \`pre₂ ++ M.reverse ++ pre₁\`. -/
lemma comb_run_move (hmove : move = true) (M : List Bool) :
    ∃ N, N ≤ 4 * M.length + 4 * pre₁.length + 2 * pre₂.length + 5 ∧
      (flip bind (combTM false pre₁ move pre₂).step)^[N] (some (initList (combTM false pre₁ move pre₂) M)) =
        some (haltList (combTM false pre₁ move pre₂) (pre₁.reverse ++ M ++ pre₂)) := by
  obtain ⟨N₁, hN₁, h₁⟩ := mv1_loop false pre₁ move pre₂ (pre₁.reverse ++ M) none []
  obtain ⟨N₂, hN₂, h₂⟩ := mv2_loop false pre₁ move pre₂ (pre₂.reverse ++ (pre₁.reverse ++ M).reverse ++ [])
    none []
  refine ⟨N₂ + (1 + (N₁ + 1)), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil] at hN₁ hN₂
    omega
  · rw [initList_combTM, haltList_combTM]
    have s₀ : (flip bind (combTM false pre₁ move pre₂).step)^[1]
        (some (cfgB (some (if false then 0 else 2)) none M [])) =
        some (cfgB (some 3) none (pre₁.reverse ++ M) []) :=
      iterate_one_step (step_push₁_move false pre₁ move pre₂ hmove none M [])
    have s₁ := iterate_one_step (step_push₂ false pre₁ move pre₂ none [] ((pre₁.reverse ++ M).reverse ++ []))
    simp only [Bool.false_eq_true, if_false, List.append_nil] at s₀ h₁ h₂ ⊢
    have s₁' : (flip bind (combTM false pre₁ move pre₂).step)^[1]
        (some (cfgB (some 5) none [] ((pre₁.reverse ++ M).reverse))) =
        some (cfgB (some 6) none [] (pre₂.reverse ++ (pre₁.reverse ++ M).reverse)) := by
      simpa only [List.append_nil] using s₁
    have h₂' : (flip bind (combTM false pre₁ move pre₂).step)^[N₂]
        (some (cfgB (some 6) none [] (pre₂.reverse ++ (pre₁.reverse ++ M).reverse))) =
        some (cfgB none none (pre₁.reverse ++ M ++ pre₂) []) := by
      simpa [List.reverse_append, List.append_assoc] using h₂
    have c₁ := iterate_chain _ s₀ h₁
    have c₂ := iterate_chain _ c₁ s₁'
    exact iterate_chain _ c₂ h₂'

/-- Whole run without erasing and without the move phase: output \`pre₁.reverse ++ M\`. -/
lemma comb_run_nomove (hmove : move = false) (M : List Bool) :
    ∃ N, N ≤ 1 ∧
      (flip bind (combTM false pre₁ move pre₂).step)^[N] (some (initList (combTM false pre₁ move pre₂) M)) =
        some (haltList (combTM false pre₁ move pre₂) (pre₁.reverse ++ M)) := by
  refine ⟨1, le_refl 1, ?_⟩
  rw [initList_combTM, haltList_combTM]
  simpa using iterate_one_step (step_push₁_halt false pre₁ move pre₂ hmove none M [])

/-- Whole run that erases the input and halts: output \`pre₁.reverse\`. -/
lemma comb_run_erase (hmove : move = false) (M : List Bool) :
    ∃ N, N ≤ M.length + 2 ∧
      (flip bind (combTM true pre₁ move pre₂).step)^[N] (some (initList (combTM true pre₁ move pre₂) M)) =
        some (haltList (combTM true pre₁ move pre₂) pre₁.reverse) := by
  obtain ⟨N₁, hN₁, h₁⟩ := erase_loop true pre₁ move pre₂ M none []
  refine ⟨1 + N₁, by omega, ?_⟩
  rw [initList_combTM, haltList_combTM]
  have s₂ := iterate_one_step (step_push₁_halt true pre₁ move pre₂ hmove none [] [])
  simp only [if_true, List.append_nil] at h₁ s₂ ⊢
  exact iterate_chain _ h₁ s₂

lemma cast_eq_id_list {α : Type} (hk : α = Bool) (l : List Bool) :
    List.map (Equiv.cast hk).invFun l = cast (congrArg List hk).symm l := by
  subst hk
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, ih]; rfl

/-- Polynomial-time computability from an explicit machine and a linear step bound. -/
noncomputable def polyTime_of_comb (f : List Bool → List Bool) (tm : FinTM2) (hk₀ : tm.Γ tm.k₀ = Bool)
    (hk₁ : tm.Γ tm.k₁ = Bool) (c d : ℕ)
    (hrun : ∀ w : List Bool, ∃ N, N ≤ c * w.length + d ∧
      (flip bind tm.step)^[N] (some (initList tm (cast (congrArg List hk₀).symm w))) =
        some (haltList tm (cast (congrArg List hk₁).symm (f w)))) :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool f where
  tm := tm
  inputAlphabet := Equiv.cast hk₀
  outputAlphabet := Equiv.cast hk₁
  time := Polynomial.C c * Polynomial.X + Polynomial.C d
  outputsFun w := by
    let N := (hrun w).choose
    have hN := (hrun w).choose_spec.1
    have hr := (hrun w).choose_spec.2
    refine ⟨⟨N, ?_⟩, ?_⟩
    · have e₀ : List.map (Equiv.cast hk₀).invFun (LiuPass.finEncodingListBool.encode w) =
          cast (congrArg List hk₀).symm w := by
        exact cast_eq_id_list hk₀ _
      have e₁ : List.map (Equiv.cast hk₁).invFun (LiuPass.finEncodingListBool.encode (f w)) =
          cast (congrArg List hk₁).symm (f w) := by
        exact cast_eq_id_list hk₁ _
      simp only [Option.map_some]
      rw [e₀, e₁]
      exact hr
    · simp only [LiuPass.finEncodingListBool, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact hN

lemma cast_bool_map (hk : (fun _ : Bool => Bool) false = Bool) (l : List Bool) :
    List.map (Equiv.cast hk).invFun l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, ih]; rfl

/-- Prepending a fixed bit string is polynomial-time computable. -/
noncomputable def prependBits_polyTime (c : List Bool) :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool
      (fun w => c ++ w) :=
  polyTime_of_comb (fun w => c ++ w) (combTM false c.reverse false []) rfl rfl 0 1 (fun w => by
    obtain ⟨N, hN, hr⟩ := comb_run_nomove c.reverse false [] rfl w
    refine ⟨N, by omega, ?_⟩
    simpa [List.map_id, Equiv.cast, List.reverse_reverse] using hr)

/-- Appending a fixed bit string is polynomial-time computable. -/
noncomputable def appendBits_polyTime (c : List Bool) :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool
      (fun w => w ++ c) :=
  polyTime_of_comb (fun w => w ++ c) (combTM false [] true c) rfl rfl 4 (2 * c.length + 5)
    (fun w => by
    obtain ⟨N, hN, hr⟩ := comb_run_move [] true c rfl w
    refine ⟨N, by simp only [List.length_nil] at hN; omega, ?_⟩
    simpa [List.map_id, Equiv.cast] using hr)

/-- The reversal machine: move the input stack onto the auxiliary stack (which is the output
stack), reversing it, then reset the state and halt. -/
def revTM : FinTM2 where
  K := Bool
  kDecidableEq := inferInstance
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Fin 8
  main := (0 : Fin 8)
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m l :=
    match l.val with
    | 0 => TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (1 : Fin 8)) (TM2.Stmt.goto fun _ => (2 : Fin 8)))
    | 1 => TM2.Stmt.push true (fun v => v.getD false) (TM2.Stmt.goto fun _ => (0 : Fin 8))
    | _ => TM2.Stmt.load (fun _ => none) TM2.Stmt.halt

lemma rev_m0 : revTM.m (0 : Fin 8) = TM2.Stmt.pop false (fun _ o => o)
    (TM2.Stmt.branch Option.isSome (TM2.Stmt.goto fun _ => (1 : Fin 8)) (TM2.Stmt.goto fun _ => (2 : Fin 8))) := rfl
lemma rev_m1 : revTM.m (1 : Fin 8) =
    TM2.Stmt.push true (fun v => v.getD false) (TM2.Stmt.goto fun _ => (0 : Fin 8)) := rfl
lemma rev_m2 : revTM.m (2 : Fin 8) = TM2.Stmt.load (fun _ => none) TM2.Stmt.halt := rfl

lemma initList_revTM (w : List Bool) : initList revTM w = cfgB (some (0 : Fin 8)) none w [] := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k
  · rfl
  · rfl

lemma haltList_revTM (w : List Bool) : haltList revTM w = cfgB none none [] w := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k
  · rfl
  · rfl

lemma step_rev_cons (v : Option Bool) (b : Bool) (M A : List Bool) :
    TM2.step revTM.m (cfgB (some (0 : Fin 8)) v (b :: M) A) = some (cfgB (some (1 : Fin 8)) (some b) M A) := by
  simp only [cfgB, TM2.step, rev_m0, stepAux, stkB_false, List.head?_cons, List.tail_cons,
    Option.isSome_some, cond_true]
  rw [update_stkB_false]

lemma step_rev_nil (v : Option Bool) (A : List Bool) :
    TM2.step revTM.m (cfgB (some (0 : Fin 8)) v [] A) = some (cfgB (some (2 : Fin 8)) none [] A) := by
  simp only [cfgB, TM2.step, rev_m0, stepAux, stkB_false, List.head?_nil, List.tail_nil,
    Option.isSome_none, cond_false]
  rw [update_stkB_false]

lemma step_rev_push (b : Bool) (M A : List Bool) :
    TM2.step revTM.m (cfgB (some (1 : Fin 8)) (some b) M A) = some (cfgB (some (0 : Fin 8)) (some b) M (b :: A)) := by
  simp only [cfgB, TM2.step, rev_m1, stepAux, stkB_true, Option.getD_some]
  rw [update_stkB_true]

lemma step_rev_end (v : Option Bool) (A : List Bool) :
    TM2.step revTM.m (cfgB (some (2 : Fin 8)) v [] A) = some (cfgB none none [] A) := by
  simp only [cfgB, TM2.step, rev_m2, stepAux]

lemma reverseTM_loop (M : List Bool) :
    ∀ (v : Option Bool) (A : List Bool), ∃ N, N ≤ (2 : Fin 8) * M.length + (2 : Fin 8) ∧
      (flip bind revTM.step)^[N] (some (cfgB (some (0 : Fin 8)) v M A)) =
        some (cfgB none none [] (M.reverse ++ A)) := by
  induction M with
  | nil =>
    intro v A
    refine ⟨(2 : Fin 8), by simp, ?_⟩
    exact iterate_chain _ (iterate_one_step (step_rev_nil v A))
      (iterate_one_step (step_rev_end none A))
  | cons b M ih =>
    intro v A
    obtain ⟨N, hN, hrun⟩ := ih (some b) (b :: A)
    refine ⟨N + (2 : Fin 8), by simp only [List.length_cons]; omega, ?_⟩
    have := iterate_chain _ (iterate_chain _
      (iterate_one_step (step_rev_cons v b M A))
      (iterate_one_step (step_rev_push b M A))) hrun
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Reversing a bit string is polynomial-time computable. -/
noncomputable def reverseBits_polyTime :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool List.reverse :=
  polyTime_of_comb List.reverse revTM rfl rfl 2 2 (fun w => by
    obtain ⟨N, hN, hr⟩ := reverseTM_loop w none []
    refine ⟨N, by omega, ?_⟩
    rw [initList_revTM, haltList_revTM]
    simpa using hr)

/-- Every constant bit-string function is polynomial-time computable. -/
noncomputable def constBits_polyTime (c : List Bool) :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool
      (fun _ => c) :=
  polyTime_of_comb (fun _ => c) (combTM true c.reverse false []) rfl rfl 1 2 (fun w => by
    obtain ⟨N, hN, hr⟩ := comb_run_erase c.reverse false [] rfl w
    refine ⟨N, by omega, ?_⟩
    simpa [List.map_id, Equiv.cast, List.reverse_reverse] using hr)

/-- \`w ↦ pairBits c w\` (pairing with a fixed left string) is polynomial-time computable. -/
noncomputable def pairBitsLeft_polyTime (c : List Bool) :
    TM2ComputableInPolyTime LiuPass.finEncodingListBool LiuPass.finEncodingListBool
      (fun w => pairBits c w) :=
  prependBits_polyTime (LiuPass.sdNat c.length ++ c)



#print axioms full_prg_distinguisher_reduction_uncond
#print axioms prependBits_polyTime
#print axioms appendBits_polyTime
#print axioms reverseBits_polyTime
#print axioms constBits_polyTime
#print axioms pairBitsLeft_polyTime

end EllipticCurve_y2_x3_x2_12.A2Follow

