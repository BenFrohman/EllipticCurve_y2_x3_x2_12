/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve_y2_x3_x2_12.A2Follow.SanityChecks

/-!
# Semantic adequacy between tape functions and the `Fin (2 ^ n)` probability space

`BitCodec` is a fixed-length codec; `ImplementsOnBits` says a tape function `List Bool → List Bool`
computes a map `Bits n → Bits m` on codewords; `distinguisher_matches_bits` shows the tape-level
distinguisher accepts `encode y` exactly when `G_bits (f_bits y) = y`.
-/

namespace EllipticCurve_y2_x3_x2_12.A2Follow

/-- Fixed-length codec between `Bits n` and `n`-bit lists. -/
structure BitCodec (n : ℕ) where
  encode : Bits n → List Bool
  decode : List Bool → Option (Bits n)
  encode_length : ∀ x : Bits n, (encode x).length = n
  decode_encode : ∀ x : Bits n, decode (encode x) = some x
  encode_injective : Function.Injective encode

/-- `g_tm` implements `g_bits` on codewords. -/
def ImplementsOnBits {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m)
    (g_tm : List Bool → List Bool) (g_bits : Bits n → Bits m) : Prop :=
  ∀ x : Bits n, g_tm (Cₙ.encode x) = Cₘ.encode (g_bits x)

/-- Composition preserves implementation. -/
lemma implements_comp {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m)
    {f_tm : List Bool → List Bool} {f_bits : Bits m → Bits n}
    {G_tm : List Bool → List Bool} {G_bits : Bits n → Bits m}
    (hf : ImplementsOnBits Cₘ Cₙ f_tm f_bits) (hG : ImplementsOnBits Cₙ Cₘ G_tm G_bits) :
    ImplementsOnBits Cₘ Cₘ (G_tm ∘ f_tm) (G_bits ∘ f_bits) := by
  intro y
  show G_tm (f_tm (Cₘ.encode y)) = Cₘ.encode (G_bits (f_bits y))
  rw [hf y, hG (f_bits y)]

/-- Adequacy: the tape-level distinguisher accepts `encode y` iff `G_bits (f_bits y) = y`. -/
theorem distinguisher_matches_bits {n m : ℕ} (Cₙ : BitCodec n) (Cₘ : BitCodec m)
    {G_tm f_tm : List Bool → List Bool} {G_bits : Bits n → Bits m} {f_bits : Bits m → Bits n}
    (hG : ImplementsOnBits Cₙ Cₘ G_tm G_bits) (hf : ImplementsOnBits Cₘ Cₙ f_tm f_bits)
    (y : Bits m) :
    decide (G_tm (f_tm (Cₘ.encode y)) = Cₘ.encode y) = true ↔ G_bits (f_bits y) = y := by
  rw [decide_eq_true_iff]
  have h_round : G_tm (f_tm (Cₘ.encode y)) = Cₘ.encode (G_bits (f_bits y)) :=
    implements_comp Cₙ Cₘ hf hG y
  rw [h_round]
  exact Cₘ.encode_injective.eq_iff

end EllipticCurve_y2_x3_x2_12.A2Follow
