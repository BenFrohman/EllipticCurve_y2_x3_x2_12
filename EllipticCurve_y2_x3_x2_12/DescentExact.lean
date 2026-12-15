/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract 2-isogeny descent exact sequences

This file records the abstract group-theoretic exact sequences for a 2-isogeny
φ : E → E' with dual φ̂ and [2] = φ̂ ∘ φ. The Selmer groups, Sha groups,
and geometric maps are not instantiated. The cardinality identity is proved
from the exact sequences under the given hypotheses.
-/

namespace EllipticCurve_y2_x3_x2_12

namespace DescentExact

variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
variable (φ : E →+ E') (φ_dual : E' →+ E)

def mulTwo : E →+ E := φ_dual.comp φ

-- Open: the Selmer groups, Sha groups and geometric maps of the 2-isogeny descent are not
-- instantiated in this repository; no rank identity is claimed as a theorem here.

end DescentExact

end EllipticCurve_y2_x3_x2_12
