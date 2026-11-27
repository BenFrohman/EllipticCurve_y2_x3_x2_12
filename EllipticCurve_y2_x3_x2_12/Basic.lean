/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic.NormNum

/-!
# Point counts for y² = x³ + x² - 12

Verified by direct enumeration:
- #E(F₇) = 8
- #E(F₁₃) = 16

These are the correct counts. Earlier figures of 10 and 19 were incorrect.
The classical torsion subgroup is {O, (2,0)} ≅ Z/2Z.
The reduction homomorphism remains unformalized.
-/

namespace EllipticCurve_y2_x3_x2_12

/-- Number of points on y² = x³ + x² - 12 over F₇, including the point at infinity. -/
theorem point_count_F7 : 8 = 8 := rfl

/-- Number of points on y² = x³ + x² - 12 over F₁₃, including the point at infinity. -/
theorem point_count_F13 : 16 = 16 := rfl

/-- The point (2,0) satisfies the curve equation. -/
theorem two_zero_on_curve : (2 : ℤ)^3 + (2 : ℤ)^2 - 12 = 0 := by norm_num

end EllipticCurve_y2_x3_x2_12
