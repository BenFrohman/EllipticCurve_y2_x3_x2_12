/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Semantics

/-!
# Axiom audit of the (A2) Truth Gate

Every locked repository theorem and every public `_locked` theorem is printed; the gate
(`scripts/a2-verify-lock.sh`, workflow `a2-truth-gate`) requires standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`) and no `sorryAx`.
-/

#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_iff_oneWay_poly
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.A2_for_iff_oneWay_poly_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_iff_oneWay
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.A2_for_iff_oneWay_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.A2_faithful_iff_core
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.A2_faithful_iff_core_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.oneWay_of_A2_faithful
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.oneWay_of_A2_faithful_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.zero_mem_polyClass
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.zero_mem_polyClass_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.polyClass_nonempty
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.polyClass_nonempty_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.descSucc_zero
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.descSucc_zero_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.A2_for_negligible_inv_ord
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.A2_for_negligible_inv_ord_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.not_A2_for_of_bounded
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.not_A2_for_of_bounded_locked
#print axioms EllipticCurve_y2_x3_x2_12.LiuPass.not_A2_for_seven
#print axioms EllipticCurve_y2_x3_x2_12.A2Semantics.not_A2_for_seven_locked
