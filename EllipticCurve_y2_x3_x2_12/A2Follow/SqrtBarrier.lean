/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.ShoupPMF
import Mathlib.Data.Real.Sqrt

/-!
# Square-root query barrier from Shoup's bound

From `prob_rand_dlog_success_le_sq` (`Pr ≤ (q+2)²/(2p)`), any randomized generic algorithm
whose real-game success probability is at least `ε > 0` must make
`q ≥ √(2 p ε) − 2` oracle queries. This is the classical Ω(√p) barrier for constant
`ε`, stated as a Lean theorem over the same equality-pattern handle model.

The matching upper bound (baby-step giant-step / Pollard rho) is classical and is **not**
formalized here; "tightness" is therefore a classical citation, not a kernel claim.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

namespace Shoup

open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]

/-- **Square-root query barrier.** If a randomized generic algorithm making `q` queries
succeeds with real-game probability at least `ε > 0`, then
`(q : ℝ) + 2 ≥ Real.sqrt (2 * p * ε)`. In particular, constant success forces
`q = Ω(√p)` queries. -/
theorem queries_ge_of_rand_dlog_success {M : Type} (A : RandGenericAlg p M) (q : ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hSucc : ε ≤ ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal) :
    Real.sqrt (2 * (p : ℝ) * ε) ≤ (q : ℝ) + 2 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hbound := prob_rand_dlog_success_le_sq (p := p) A q
  have hle : ε ≤ ((q : ℝ) + 2) ^ 2 / (2 * p) := hSucc.trans hbound
  have hden : (0 : ℝ) < 2 * p := mul_pos (by norm_num) hp
  have hmul : ε * (2 * p) ≤ ((q : ℝ) + 2) ^ 2 := (le_div_iff₀ hden).1 hle
  have hnonneg : (0 : ℝ) ≤ 2 * p * ε := by nlinarith [hε.le, hp.le]
  have hmul' : 2 * (p : ℝ) * ε ≤ ((q : ℝ) + 2) ^ 2 := by
    convert hmul using 1; ring
  have hq2 : (0 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (Nat.zero_le (q + 2))
  exact (Real.sqrt_le_iff).2 ⟨hq2, by simpa [pow_two] using hmul'⟩

/-- Special case: success probability `≥ 1/2` forces `(q : ℝ) + 2 ≥ Real.sqrt p`. -/
theorem queries_ge_sqrt_p_of_half {M : Type} (A : RandGenericAlg p M) (q : ℕ)
    (hSucc : (1 / 2 : ℝ) ≤ ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal) :
    Real.sqrt (p : ℝ) ≤ (q : ℝ) + 2 := by
  have h := queries_ge_of_rand_dlog_success A q (1 / 2) (by norm_num) hSucc
  have heq : Real.sqrt (2 * (p : ℝ) * (1 / 2)) = Real.sqrt (p : ℝ) := by
    congr 1
    ring
  exact heq ▸ h

end Shoup

end EllipticCurve_y2_x3_x2_12.A2Follow
