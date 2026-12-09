/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.LiuPass.A2

/-!
# A concrete polynomial-time machine: the constant-`0` adversary

`zeroTM` pops its whole input and halts with an empty output stack (`decodeNat [] = 0`).
It runs in `|input| + 1` steps, so the class `polyClass` is non-empty and contains the
constant adversary `Q ↦ 0`. Used by the faithfulness audit (`A2Audit.lean`).
-/

namespace EllipticCurve_y2_x3_x2_12

namespace LiuPass

open Computability Turing

/-- One stack of bits; loop: pop, and halt once the stack was empty. -/
def zeroTM : FinTM2 where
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
    (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => ()) TM2.Stmt.halt)

/-- Configurations of `zeroTM`. -/
abbrev ZCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool

theorem zeroTM_step_cons (b : Bool) (s : List Bool) (v : Bool) :
    (flip bind zeroTM.step) (some (TM2.Cfg.mk (some ()) v (fun _ => b :: s) : ZCfg)) =
      some (TM2.Cfg.mk (some ()) true (fun _ => s) : ZCfg) := rfl

theorem zeroTM_iter (s : List Bool) (v : Bool) :
    (flip bind zeroTM.step)^[s.length + 1] (some (TM2.Cfg.mk (some ()) v (fun _ => s) : ZCfg)) =
      some (TM2.Cfg.mk none false (fun _ => []) : ZCfg) := by
  induction s generalizing v with
  | nil => rfl
  | cons b s ih =>
    show (flip bind zeroTM.step)^[s.length + 1]
        ((flip bind zeroTM.step) (some (TM2.Cfg.mk (some ()) v (fun _ => b :: s) : ZCfg))) = _
    rw [zeroTM_step_cons]
    exact ih true

theorem zeroTM_initList (l : List Bool) :
    initList zeroTM l = (TM2.Cfg.mk (some ()) false (fun _ => l) : ZCfg) := rfl

theorem zeroTM_haltList : haltList zeroTM [] = (TM2.Cfg.mk none false (fun _ => []) : ZCfg) := rfl

theorem zeroTM_run (l : List Bool) :
    (flip bind zeroTM.step)^[l.length + 1] (some (initList zeroTM l)) =
      some (haltList zeroTM []) := by
  rw [zeroTM_initList, zeroTM_haltList]
  exact zeroTM_iter l false

/-- `zeroTM` computes the constant map to `[]` in time `|input| + 1`. -/
noncomputable def zeroComputer :
    TM2ComputableInPolyTime finEncodingListBool finEncodingListBool (fun _ => []) where
  tm := zeroTM
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := Polynomial.X + 1
  outputsFun a := by
    unfold TM2OutputsInTime
    exact ⟨⟨_, zeroTM_run _⟩, by simp⟩

theorem decodeNat_nil : decodeNat [] = 0 := by
  first
  | rfl
  | simp [decodeNat, decodeNum]

end LiuPass

end EllipticCurve_y2_x3_x2_12
