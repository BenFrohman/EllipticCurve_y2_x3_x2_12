/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Computability.TMComputable
import Mathlib.Computability.Encoding
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Real.Sqrt
import EllipticCurve_y2_x3_x2_12.A2Follow.Bridge
import EllipticCurve_y2_x3_x2_12.A2Follow.SqrtBarrier

/-!
# Truth Gate lock for the (A2) follow-up paper (`paper/a2-followup.tex`)

Per-theorem locks for every theorem that paper states as Lean-checked. Correspondences are
two-directional and never `Iff.rfl`. Public theorems are `(intended_correspondence).mp` only.
Conjecture A2 and `P ≠ NP` are not proved.
-/

namespace EllipticCurve_y2_x3_x2_12.A2FollowupSemantics

open Computability Turing WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

-- BEGIN PAPER TRANSCRIPTION
namespace Paper

noncomputable section

def Ecv (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, 1, 0, 0, -12⟩

structure Inst where
  p : ℕ
  prime : p.Prime
  good : ¬ p ∣ 30
  pt : (Ecv (ZMod p)).toAffine.Point

abbrev Pts (F : ℕ → Inst) (n : ℕ) : Type := (Ecv (ZMod (F n).p)).toAffine.Point

def Inst.ord (I : Inst) : ℕ :=
  haveI : Fact I.p.Prime := ⟨I.prime⟩
  addOrderOf I.pt

def invP (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) (n : ℕ) : ℚ :=
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  (({k : ℕ | k < (F n).ord ∧ (A n (k • (F n).pt)) • (F n).pt = k • (F n).pt}.ncard : ℕ) : ℚ) /
    ((F n).ord : ℚ)

def Negl (ε : ℕ → ℚ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ (((n : ℚ) + 1) ^ c)⁻¹

def boolEnc : FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstanceAs (Fintype Bool)

def sd (m : ℕ) : List Bool := (encodeNat m).foldr (fun b acc => b :: b :: acc) [true, false]

def ptCode {p : ℕ} : (Ecv (ZMod p)).toAffine.Point → List Bool
  | .zero => [false]
  | @Point.some _ _ _ x y _ => true :: (sd x.val ++ sd y.val)

def inp (F : ℕ → Inst) (n : ℕ) (Q : Pts F n) : List Bool :=
  List.replicate n true ++ false :: (sd (F n).p ++ ptCode (F n).pt ++ ptCode Q)

def PolyAdv (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc f) ∧
    ∀ n Q, A n Q = decodeNat (f (inp F n Q))

def redP (F : ℕ → Inst) (A : ∀ n, Pts F n → ℕ) : ∀ n, Pts F n → ℕ :=
  fun n Q => A n Q % (F n).ord

def InCls (F : ℕ → Inst) (B : ∀ n, Pts F n → ℕ) : Prop :=
  ∃ A, PolyAdv F A ∧ (B = A ∨ B = redP F A)

def descP (F : ℕ → Inst) (B : ∀ n, Pts F n → ℕ) (n : ℕ) : ℚ :=
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  (({k : ℕ | k < (F n).ord ∧ B n (k • (F n).pt) = sInf {m : ℕ | m • (F n).pt = k • (F n).pt}}.ncard
      : ℕ) : ℚ) / ((F n).ord : ℚ)

def A2I (F : ℕ → Inst) : Prop := ∀ B, InCls F B → Negl (descP F B)

def Samp (F : ℕ → Inst) : Prop :=
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc boolEnc g) ∧
    ∀ n, g (List.replicate n true) = sd (F n).p ++ ptCode (F n).pt

def open_hypothesis : Prop := ∃ F, Samp F ∧ A2I F

def PerfectInv : Prop :=
  ∀ F, Samp F → ∃ A, PolyAdv F A ∧ ∀ n, invP F A n = 1

def pairBits (x w : List Bool) : List Bool :=
  sd x.length ++ x ++ w

def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc finEncodingBoolBool f) ∧
    ∀ x, x ∈ L ↔ f x = true

def InNP (L : Set (List Bool)) : Prop :=
  ∃ V : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime boolEnc finEncodingBoolBool V) ∧
    ∃ c : ℕ, ∀ x, x ∈ L ↔ ∃ w, w.length ≤ (x.length + 1) ^ c ∧ V (pairBits x w) = true

def Peq : Prop := ∀ L, InNP L → InP L
def Pne : Prop := ¬ Peq

def HypPeq : Prop := Peq → PerfectInv

def rgReal {p : ℕ} {M : Type} (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (x : ZMod p) :
    List M → List (ZMod p) × List (List Bool)
  | [] => ([1, x], [[], [decide (1 = x)]])
  | m :: ms =>
    let s := rgReal Qm x ms
    let c := Qm m
    let v := c.2.2.1 * s.1.getD c.1 0 + c.2.2.2 * s.1.getD c.2.1 0
    (s.1 ++ [v], s.2 ++ [s.1.map (fun u => decide (u = v))])

def rgPlay {p : ℕ} {M : Type} (St : List M → List (List Bool) → PMF M)
    (view : List M → List (List Bool)) : ℕ → PMF (List M)
  | 0 => PMF.pure []
  | k + 1 => (rgPlay (p := p) St view k).bind fun ms =>
      (St ms (view ms)).bind fun m => PMF.pure (m :: ms)

noncomputable def realG {p : ℕ} [Fact p.Prime] {M : Type} (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p)) (q : ℕ) :
    PMF ((List M × ZMod p) × ZMod p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (rgPlay (p := p) St (fun ms => (rgReal Qm x ms).2) q).bind fun ms =>
      (Gs ms (rgReal Qm x ms).2).bind fun g => PMF.pure ((ms, g), x)

end

end Paper

/--
@paper: paper/a2-followup.tex
@sha256: 11a38a5f70995b4991ca1b8f108c9d58d04a02ee7cb750dee8298fb00d6eca91
@section: The full chain
@quote: "Let $p$ be prime. For every randomized generic algorithm making $q$ queries, if the real-game probability that its guess equals the secret is at least $\varepsilon>0$, then $q+2\ge\sqrt{2p\varepsilon}$. In particular, success $\ge1/2$ forces $q+2\ge\sqrt{p}$ (\lean{queries\_ge\_sqrt\_p\_of\_half})."
-/
def paper_claim_sqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (St : List M → List (List Bool) → PMF M)
    (Qm : M → ℕ × ℕ × ZMod p × ZMod p) (Gs : List M → List (List Bool) → PMF (ZMod p))
    (q : ℕ) (ε : ℝ), 0 < ε →
    ε ≤ ((Paper.realG St Qm Gs q).toOuterMeasure {z | z.1.2 = z.2}).toReal →
    Real.sqrt (2 * (p : ℝ) * ε) ≤ (q : ℝ) + 2

/--
@paper: paper/a2-followup.tex
@sha256: 11a38a5f70995b4991ca1b8f108c9d58d04a02ee7cb750dee8298fb00d6eca91
@section: The full chain
@quote: "If every samplable family admits a polynomial-time adversary with inversion success identically $1$, then $\mathsf{A2}_{\mathrm{faithful}}$ is false."
-/
def paper_claim_notA2 : Prop :=
  Paper.PerfectInv → ¬ Paper.open_hypothesis

/--
@paper: paper/a2-followup.tex
@sha256: 11a38a5f70995b4991ca1b8f108c9d58d04a02ee7cb750dee8298fb00d6eca91
@section: The full chain
@quote: "Under the named hypothesis \lean{Hyp\_PeqNP\_implies\_perfect\_dlog} (if $\Pclass=\NPclass$, then every samplable family admits a perfect polynomial-time discrete-log inverter as a \mlean{FinTM2}), one has $\mathsf{A2}_{\mathrm{faithful}}\Rightarrow\Pclass\neq\NPclass$."
-/
def paper_claim_bridge : Prop :=
  Paper.HypPeq → Paper.open_hypothesis → Paper.Pne

-- END PAPER TRANSCRIPTION

section Entries

open EllipticCurve_y2_x3_x2_12.LiuPass
open EllipticCurve_y2_x3_x2_12.A2Follow
open EllipticCurve_y2_x3_x2_12.A2Follow.Shoup

noncomputable section

/-! ### Inst bridge -/

def toRepo (F : ℕ → Paper.Inst) : ℕ → CurveInstance :=
  fun n => { p := (F n).p, hp := ⟨(F n).prime⟩, good := (F n).good, P := (F n).pt }

def ofRepo (I : ℕ → CurveInstance) : ℕ → Paper.Inst :=
  fun n => { p := (I n).p, prime := (I n).hp.out, good := (I n).good, pt := (I n).P }

theorem foldr_dbl (l t : List Bool) :
    l.foldr (fun b acc => b :: b :: acc) t = l.flatMap (fun b => [b, b]) ++ t := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem sd_eq (m : ℕ) : Paper.sd m = sdNat m := by
  unfold Paper.sd sdNat; exact foldr_dbl _ _

theorem ptCode_eq {p : ℕ} [Fact p.Prime] (Q : (Paper.Ecv (ZMod p)).toAffine.Point) :
    Paper.ptCode Q = encPoint Q := by
  rcases Q with _ | @⟨x, y, h⟩
  · rfl
  · simp [Paper.ptCode, encPoint, pointCoords, sd_eq]

theorem inp_eq (F : ℕ → Paper.Inst) (n : ℕ) (Q : Paper.Pts F n) :
    Paper.inp F n Q = advInput (toRepo F) n Q := by
  haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
  simp only [Paper.inp, advInput, toRepo, ptCode_eq, sd_eq]

theorem negl_iff (ε : ℕ → ℚ) : Paper.Negl ε ↔ Negligible ε := by
  constructor <;> intro h c <;> obtain ⟨N, hN⟩ := h c <;>
    exact ⟨N, fun n hn => by have := hN n hn; simpa [one_div] using this⟩

lemma invSucc_eq_ncard' {F : GenFamily} (A : Adv F) :
    invSucc F A = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ (A n (k • F.P n)) • F.P n = k • F.P n}.ncard : ℚ) /
        (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold invSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3; ext k; simp [GenFamily.gen]

lemma minDesc_gen_eq_sInf' {F : GenFamily} (n k : ℕ) :
    F.minDesc n (F.gen n k) = sInf {m | F.gen n m = F.gen n k} := by
  have hex : ∃ m, F.gen n m = F.gen n k := ⟨k, rfl⟩
  apply le_antisymm
  · have hmem : sInf {m | F.gen n m = F.gen n k} ∈ {m | F.gen n m = F.gen n k} :=
      Nat.sInf_mem hex
    unfold GenFamily.minDesc; rw [dif_pos hex]; exact Nat.find_min' hex hmem
  · unfold GenFamily.minDesc; rw [dif_pos hex]; exact Nat.sInf_le (Nat.find_spec hex)

lemma descSucc_eq_ncard' {F : GenFamily} (B : Adv F) :
    descSucc F B = fun n =>
      ({k | k < addOrderOf (F.P n) ∧ B n (k • F.P n) = sInf {m | m • F.P n = k • F.P n}}.ncard
        : ℚ) / (addOrderOf (F.P n) : ℚ) := by
  funext n
  unfold descSucc
  rw [show F.ord n = addOrderOf (F.P n) from rfl, ← Set.ncard_coe_finset]
  congr 3; ext k
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq,
    minDesc_gen_eq_sInf']
  rfl

theorem invP_eq (F : ℕ → Paper.Inst) (A : ∀ n, Paper.Pts F n → ℕ) (n : ℕ) :
    Paper.invP F A n = invSucc (curveFamily (toRepo F)) A n :=
  (congrFun (invSucc_eq_ncard' (F := curveFamily (toRepo F)) A) n).symm

theorem descP_eq (F : ℕ → Paper.Inst) (B : ∀ n, Paper.Pts F n → ℕ) (n : ℕ) :
    Paper.descP F B n = descSucc (curveFamily (toRepo F)) B n :=
  (congrFun (descSucc_eq_ncard' (F := curveFamily (toRepo F)) B) n).symm

theorem polyAdv_iff (F : ℕ → Paper.Inst) (A : ∀ n, Paper.Pts F n → ℕ) :
    Paper.PolyAdv F A ↔ PolyTimeAdv (toRepo F) A := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, fun n Q => by rw [← inp_eq]; exact h n Q⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, fun n Q => by rw [inp_eq]; exact h n Q⟩

theorem incls_iff (F : ℕ → Paper.Inst) (B : ∀ n, Paper.Pts F n → ℕ) :
    Paper.InCls F B ↔ (polyClass (toRepo F)).mem B := by
  constructor
  · rintro ⟨A, hA, hB⟩; exact ⟨A, (polyAdv_iff F A).1 hA, hB⟩
  · rintro ⟨A, hA, hB⟩; exact ⟨A, (polyAdv_iff F A).2 hA, hB⟩

theorem a2_iff (F : ℕ → Paper.Inst) : Paper.A2I F ↔ A2_for (toRepo F) := by
  constructor
  · intro h B hB
    have h1 := h B ((incls_iff F B).2 hB)
    have e : Paper.descP F B = descSucc (curveFamily (toRepo F)) B := funext (descP_eq F B)
    exact (negl_iff _).1 (by rw [← e]; exact h1)
  · intro h B hB
    have e : Paper.descP F B = descSucc (curveFamily (toRepo F)) B := funext (descP_eq F B)
    rw [e]; exact (negl_iff _).2 (h B ((incls_iff F B).1 hB))

theorem samp_iff (F : ℕ → Paper.Inst) : Paper.Samp F ↔ Samplable (toRepo F) := by
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun n => ?_⟩
    haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
    simpa [ptCode_eq, sd_eq] using h n
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun n => ?_⟩
    haveI : Fact (F n).p.Prime := ⟨(F n).prime⟩
    simpa [sd_eq, ptCode_eq] using h n

theorem exists_family (Pr : (ℕ → CurveInstance) → Prop) :
    (∃ F : ℕ → Paper.Inst, Pr (toRepo F)) ↔ ∃ I : ℕ → CurveInstance, Pr I :=
  ⟨fun ⟨F, h⟩ => ⟨toRepo F, h⟩, fun ⟨I, h⟩ => ⟨ofRepo I, by convert h⟩⟩

theorem open_iff : Paper.open_hypothesis ↔ A2_faithful :=
  (exists_congr fun F => and_congr (samp_iff F) (a2_iff F)).trans
    (exists_family (fun I => Samplable I ∧ A2_for I))

theorem perfect_iff : Paper.PerfectInv ↔ PerfectPolyInverter := by
  constructor
  · intro h I hS
    -- Use exists_family style transport on the single family I
    let F := ofRepo I
    have hI : toRepo F = I := by
      funext n; simp [toRepo, ofRepo, F]
    have hS' : Paper.Samp F := (samp_iff F).2 (by simpa [hI] using hS)
    obtain ⟨A, hA, h1⟩ := h F hS'
    refine ⟨A, (polyAdv_iff F A).1 hA, fun n => ?_⟩
    simpa [hI, invP_eq F A n] using h1 n
  · intro h F hS
    obtain ⟨A, hA, h1⟩ := h (toRepo F) ((samp_iff F).1 hS)
    refine ⟨A, (polyAdv_iff F A).2 hA, fun n => (invP_eq F A n).trans (h1 n)⟩

theorem pair_eq (x w : List Bool) : Paper.pairBits x w = pairBits x w := by
  simp [Paper.pairBits, pairBits, sd_eq]

theorem boolEnc_eq : Paper.boolEnc = finEncodingListBool := rfl

theorem inP_iff (L : Set (List Bool)) : Paper.InP L ↔ InP L := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, h⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, h⟩

theorem inNP_iff (L : Set (List Bool)) : Paper.InNP L ↔ InNP L := by
  constructor
  · rintro ⟨V, hV, c, hc⟩
    refine ⟨V, hV, c, fun x => (hc x).trans ?_⟩
    constructor
    · intro ⟨w, hw, hV'⟩
      refine ⟨w, hw, ?_⟩
      convert hV' using 2
      exact (pair_eq x w).symm
    · intro ⟨w, hw, hV'⟩
      refine ⟨w, hw, ?_⟩
      convert hV' using 2
      exact pair_eq x w
  · rintro ⟨V, hV, c, hc⟩
    refine ⟨V, hV, c, fun x => (hc x).trans ?_⟩
    constructor
    · intro ⟨w, hw, hV'⟩
      refine ⟨w, hw, ?_⟩
      convert hV' using 2
      exact pair_eq x w
    · intro ⟨w, hw, hV'⟩
      refine ⟨w, hw, ?_⟩
      convert hV' using 2
      exact (pair_eq x w).symm

theorem peq_iff : Paper.Peq ↔ PeqNP := by
  constructor
  · intro h L hL; exact (inP_iff L).1 (h L ((inNP_iff L).2 hL))
  · intro h L hL; exact (inP_iff L).2 (h L ((inNP_iff L).1 hL))

theorem pne_iff : Paper.Pne ↔ PneNP := by
  unfold Paper.Pne PneNP
  constructor
  · intro h hP; exact h ((peq_iff).2 hP)
  · intro h hP; exact h ((peq_iff).1 hP)

theorem hyp_iff : Paper.HypPeq ↔ Hyp_PeqNP_implies_perfect_dlog := by
  constructor
  · intro h hP; exact (perfect_iff).1 (h ((peq_iff).2 hP))
  · intro h hP; exact (perfect_iff).2 (h ((peq_iff).1 hP))

/-! ### Sqrt barrier: realGame ↔ Paper.realG -/

theorem shoup_rgReal_eq {p : ℕ} [Fact p.Prime] {M : Type} (A : RandGenericAlg p M) (x : ZMod p)
    (ms : List M) : realTab A x ms = Paper.rgReal A.query x ms := by
  induction ms with
  | nil => simp [realTab, tab, push, answer, Paper.rgReal]
  | cons m ms ih =>
    simp only [realTab] at ih ⊢
    simp only [tab, push, answer, Paper.rgReal, ih]

theorem shoup_play_eq {p : ℕ} [Fact p.Prime] {M : Type} (A : RandGenericAlg p M)
    (view : List M → List (List Bool)) (k : ℕ) :
    play A view k = Paper.rgPlay (p := p) A.step view k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [play, Paper.rgPlay, ih]

theorem realGame_eq_realG {p : ℕ} [Fact p.Prime] {M : Type} (A : RandGenericAlg p M) (q : ℕ) :
    realGame A q = Paper.realG A.step A.query A.guess q := by
  simp only [realGame, outcome, Paper.realG, shoup_play_eq, shoup_rgReal_eq,
    PMF.bind_bind, PMF.pure_bind]

/-- Repository statement of the square-root barrier. -/
def formal_claim_sqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) (A : RandGenericAlg p M) (q : ℕ) (ε : ℝ),
    0 < ε →
    ε ≤ ((realGame A q).toOuterMeasure {z | z.1.2 = z.2}).toReal →
    Real.sqrt (2 * (p : ℝ) * ε) ≤ (q : ℝ) + 2

theorem intended_correspondence_sqrt : formal_claim_sqrt ↔ paper_claim_sqrt := by
  unfold formal_claim_sqrt paper_claim_sqrt
  constructor
  · intro h p _ M St Qm Gs q ε hε hSucc
    have := h p M ⟨St, Qm, Gs⟩ q ε hε
    rw [realGame_eq_realG] at this
    exact this hSucc
  · intro h p _ M A q ε hε hSucc
    have := h p M A.step A.query A.guess q ε hε
    rw [← realGame_eq_realG] at this
    exact this hSucc

theorem queries_ge_of_rand_dlog_success_locked : paper_claim_sqrt :=
  (intended_correspondence_sqrt).mp
    @EllipticCurve_y2_x3_x2_12.A2Follow.Shoup.queries_ge_of_rand_dlog_success

/-- Repository statement of `not_A2_of_perfect_poly_inverter`. -/
def formal_claim_notA2 : Prop :=
  PerfectPolyInverter → ¬ A2_faithful

theorem intended_correspondence_notA2 : formal_claim_notA2 ↔ paper_claim_notA2 := by
  unfold formal_claim_notA2 paper_claim_notA2
  constructor
  · intro h hp hOpen
    exact h ((perfect_iff).1 hp) ((open_iff).1 hOpen)
  · intro h hf hA2
    exact h ((perfect_iff).2 hf) ((open_iff).2 hA2)

theorem not_A2_of_perfect_poly_inverter_locked : paper_claim_notA2 :=
  (intended_correspondence_notA2).mp
    @EllipticCurve_y2_x3_x2_12.A2Follow.not_A2_of_perfect_poly_inverter

/-- Repository statement of `A2_faithful_implies_PneNP`. -/
def formal_claim_bridge : Prop :=
  Hyp_PeqNP_implies_perfect_dlog → A2_faithful → PneNP

theorem intended_correspondence_bridge : formal_claim_bridge ↔ paper_claim_bridge := by
  unfold formal_claim_bridge paper_claim_bridge
  constructor
  · intro h hh ho
    exact (pne_iff).2 (h ((hyp_iff).1 hh) ((open_iff).1 ho))
  · intro h hh ho
    exact (pne_iff).1 (h ((hyp_iff).2 hh) ((open_iff).2 ho))

theorem A2_faithful_implies_PneNP_locked : paper_claim_bridge :=
  (intended_correspondence_bridge).mp
    @EllipticCurve_y2_x3_x2_12.A2Follow.A2_faithful_implies_PneNP

end

end Entries

end EllipticCurve_y2_x3_x2_12.A2FollowupSemantics
