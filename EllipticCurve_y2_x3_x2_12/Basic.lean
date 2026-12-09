/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Point counts for y² = x³ + x² - 12

Kernel-checked by exhaustive enumeration (`decide +kernel`) of the affine solutions of
`y² = x³ + x² − 12` in `𝔽_p × 𝔽_p`, plus the point at infinity:
- #E(F₇) = 8
- #E(F₁₃) = 16

These are the correct counts. Earlier figures of 10 and 19 were incorrect.
(Earlier versions of this file stated these theorems as the trivial equalities `8 = 8` and
`16 = 16`; they now state the actual enumeration.)
-/

namespace EllipticCurve_y2_x3_x2_12

/-- `#E(𝔽₇) = 8`: the affine solutions of `y² = x³ + x² − 12` over `𝔽₇`, plus the point at
infinity, number `8` (exhaustive enumeration of all `49` pairs, checked by the kernel). -/
theorem point_count_F7 :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 8 := by
  decide +kernel

/-- `#E(𝔽₁₃) = 16`: the affine solutions of `y² = x³ + x² − 12` over `𝔽₁₃`, plus the point at
infinity, number `16` (exhaustive enumeration of all `169` pairs, checked by the kernel). -/
theorem point_count_F13 :
    ((Finset.univ : Finset (ZMod 13 × ZMod 13)).filter
      (fun q => q.2 ^ 2 = q.1 ^ 3 + q.1 ^ 2 - 12)).card + 1 = 16 := by
  decide +kernel

/-- The point (2,0) satisfies the curve equation. -/
theorem two_zero_on_curve : (2 : ℤ)^3 + (2 : ℤ)^2 - 12 = 0 := by norm_num

end EllipticCurve_y2_x3_x2_12
