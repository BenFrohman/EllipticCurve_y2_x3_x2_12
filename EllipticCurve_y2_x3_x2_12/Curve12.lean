/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Status for E : y² = x³ + x² - 12

Verified: discriminant, point counts over F7 and F13, rational 2-torsion
classification, absence of rational order-4 points, coordinate formulas for
the 2-isogenies, local insolubility of non-trivial phi-cosets.

Parameterized: injective reduction homomorphism at p = 7, Kummer kernel
identification, Mordell-Weil structure, dual Selmer order, rank.
-/

namespace Curve12

def E₀ (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0; a₂ := 1; a₃ := 0; a₄ := 0; a₆ := -12

-- Open: the parameterized parts listed above (injective reduction at p = 7, Kummer kernel identification,
-- Mordell-Weil structure, dual Selmer order, rank) are not formalized in this repository.

end Curve12
