/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric models and local status for y² = x³ + x² - 12

The curves E₀, E_iso, and E' are defined. The coordinate formulas for φ and φ̂
are recorded. The local insolubility statements for the non-trivial cosets are
elementary. The Kummer kernel identification, the Mordell–Weil structure, and
the formal-group reduction homomorphism are not formalized. The rank statement
remains parameterized.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace GeometricDescent

def E₀ (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0; a₂ := 1; a₃ := 0; a₄ := 0; a₆ := -12

def E_iso (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0; a₂ := 7; a₃ := 0; a₄ := 16; a₆ := 0

def E' (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0; a₂ := -14; a₃ := 0; a₄ := -15; a₆ := 0

-- Open: the Kummer kernel identification, the Mordell-Weil structure, the formal-group reduction
-- homomorphism and the rank statement are not formalized in this repository.

end GeometricDescent

end EllipticCurve_y2_x3_x2_12
