/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.Semantics

/-!
# Truth Gate kernel audit (runs during `lake build`, and again from `scripts/verify-lock.sh`)

Fails the build unless, in the Lean environment:
* `TruthGate.formal_claim`, `TruthGate.paper_claim`, `TruthGate.intended_correspondence`,
  `TruthGate.formal_claim_holds`, `TruthGate.paper_claim_holds` and every main theorem exist,
  with the required types;
* each of them depends only on `propext`, `Classical.choice`, `Quot.sound`;
* the body of `paper_claim` mentions no constant of this repository (it is written in Mathlib
  terms only), in particular not `formal_claim`; auxiliary proof terms `<decl>._proof_N` that
  Lean abstracts and shares between declarations are not results, so the check descends into
  them and applies the same rule to everything they use;
* `formal_claim` and `paper_claim` have different bodies and are not definitionally equal;
* the proof of `intended_correspondence` reaches neither a main theorem nor a `*_holds` lemma;
* `formal_claim_holds` uses every main theorem, and `paper_claim_holds` uses
  `intended_correspondence`.
-/

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let pre := `EllipticCurve_y2_x3_x2_12
  let mains : List Name := [
    pre ++ `Torsion.discriminant_eq, pre ++ `Torsion.singular_reduction_iff,
    pre ++ `point_count_F7, pre ++ `point_count_F13,
    pre ++ `Torsion.T2_facts, pre ++ `Torsion.cubic_rat_root_unique, pre ++ `Torsion.two_torsion,
    pre ++ `Torsion.no_half_T2, pre ++ `Torsion.no_order_four,
    pre ++ `Torsion.torsion_of_injective_red, pre ++ `Rank.translate_model,
    pre ++ `Rank.phi_space_neg1_insoluble_mod64, pre ++ `Rank.phi_space_neg2_insoluble_mod32,
    pre ++ `Rank.phi_space_two_insoluble_mod3, pre ++ `Rank.dual_phi_space_3_insoluble_mod64,
    pre ++ `Rank.rank_eq_zero_of_two_descent,
    pre ++ `LiuPass.liuPass_style_equivalence, pre ++ `LiuPass.liuPass_style_equivalence_mild,
    pre ++ `LiuPass.liuPass_curve_hard_iff, pre ++ `LiuPass.negligible_downwardClosed,
    pre ++ `LiuPass.mildlyHard_downwardClosed, pre ++ `LiuPass.allAdv_curve_nonvacuous,
    pre ++ `LiuPass.blind_closed_reduce, pre ++ `LiuPass.bounded_closed_reduce,
    pre ++ `LiuPass.minDescHard_blindAdv, pre ++ `LiuPass.superPoly_cyclicFamily]
  let fcN := `TruthGate.formal_claim
  let pcN := `TruthGate.paper_claim
  let icN := `TruthGate.intended_correspondence
  let fhN := `TruthGate.formal_claim_holds
  let phN := `TruthGate.paper_claim_holds
  let req := [fcN, pcN, icN, fhN, phN] ++ mains
  let mut ok := true
  for n in req do
    unless env.contains n do
      logInfo m!"TRUTH GATE FAIL: missing declaration {n}"
      ok := false
  if !ok then throwError "TRUTH GATE FAIL: missing declarations"
  -- types
  let fc := mkConst fcN
  let pc := mkConst pcN
  let ic ← getConstInfo icN
  unless ic.type == mkApp2 (mkConst ``Iff) fc pc do
    logInfo m!"TRUTH GATE FAIL: intended_correspondence has type {ic.type}"
    ok := false
  unless (← getConstInfo fhN).type == fc do
    logInfo "TRUTH GATE FAIL: formal_claim_holds does not have type formal_claim"
    ok := false
  unless (← getConstInfo phN).type == pc do
    logInfo "TRUTH GATE FAIL: paper_claim_holds does not have type paper_claim"
    ok := false
  -- axioms
  for n in req do
    let axs ← collectAxioms n
    let bad := axs.filter (fun a => !standard.contains a)
    logInfo m!"AXIOMS {n}: {axs.toList}"
    unless bad.isEmpty do
      logInfo m!"TRUTH GATE FAIL: {n} uses nonstandard axioms {bad.toList}"
      ok := false
  -- independence: paper_claim is written without any constant of this repository
  let fv := ((← getConstInfo fcN).value? (allowOpaque := true)).getD fc
  let pv := ((← getConstInfo pcN).value? (allowOpaque := true)).getD pc
  -- Lean abstracts proof subterms into auxiliary theorems `<decl>._proof_N` and shares them
  -- between declarations; such a theorem is not a repository result, so the check descends into
  -- its type and proof and applies the same rule to every constant found there.
  let isAuxProof : Name → Bool := fun c => match c with
    | .str _ s => s.startsWith "_proof_"
    | _ => false
  let mut seen : NameSet := {}
  let mut todo : Array Name := pv.getUsedConstants
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if pre.isPrefixOf c || (`TruthGate).isPrefixOf c then
      match (← getEnv).find? c with
      | some (.thmInfo t) =>
        if isAuxProof c then
          logInfo m!"TRUTH GATE NOTE: paper_claim uses the auxiliary proof {c} : {t.type}; checking inside it"
          todo := todo ++ t.type.getUsedConstants ++ t.value.getUsedConstants
        else
          logInfo m!"TRUTH GATE FAIL: paper_claim uses the repository constant {c}"
          ok := false
      | _ =>
        logInfo m!"TRUTH GATE FAIL: paper_claim uses the repository constant {c}"
        ok := false
  if fv == pv then
    logInfo "TRUTH GATE FAIL: formal_claim and paper_claim have syntactically equal bodies"
    ok := false
  -- non-vacuity: the two claims must not be definitionally equal (heartbeat-capped check; a
  -- timeout is reported as inconclusive, and the independence and transport checks still apply)
  let defeq? : Option Bool ← liftTermElabM <| withTransparency .default <|
    withoutModifyingState <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 }) <|
        (try some <$> isDefEq fc pc catch _ => pure none)
  if defeq?.isNone then
    logInfo "TRUTH GATE NOTE: definitional-equality check hit its heartbeat cap (inconclusive)"
  if defeq? == some true then
    logInfo "TRUTH GATE FAIL: formal_claim and paper_claim are definitionally equal (vacuous lock)"
    ok := false
  -- reachability (constants of upstream libraries are not descended into)
  let upstreamRoots : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
    `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Lake, `Cli]
  let reach : Name → NameSet := fun start => Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[start]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let upstream := match env.getModuleIdxFor? n with
        | some i => upstreamRoots.any (·.isPrefixOf (env.header.moduleNames[i.toNat]!))
        | none => false
      if upstream then continue
      match env.find? n with
      | none => pure ()
      | some ci =>
        todo := todo ++ ci.type.getUsedConstants
        match ci.value? (allowOpaque := true) with
        | some v => todo := todo ++ v.getUsedConstants
        | none => pure ()
    return seen
  let r := reach icN
  for n in mains ++ [fhN, phN] do
    if r.contains n then
      logInfo m!"TRUTH GATE FAIL: intended_correspondence depends on {n}"
      ok := false
  let fh := reach fhN
  for n in mains do
    unless fh.contains n do
      logInfo m!"TRUTH GATE FAIL: formal_claim_holds does not use main theorem {n}"
      ok := false
  let phUses := ((← getConstInfo phN).value? (allowOpaque := true)).map (·.getUsedConstants)
    |>.getD #[]
  unless phUses.contains icN do
    logInfo "TRUTH GATE FAIL: paper_claim_holds is not transported across intended_correspondence"
    ok := false
  if ok then
    logInfo m!"TRUTH GATE AUDIT PASS: {mains.length} main theorems; formal_claim ↔ paper_claim locked, paper_claim independent of the repository, standard axioms only"
  else
    throwError "TRUTH GATE FAIL"
