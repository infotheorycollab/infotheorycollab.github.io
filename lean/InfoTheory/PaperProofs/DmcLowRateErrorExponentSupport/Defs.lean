import InfoTheory.Core
import InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Definitions and Elementary Lemmas for Asymmetric Binary-Input DMC Low-Rate Reliability

Shared definitions and elementary properties for `paper/dmc-low-rate-error-exponent/main.tex`,
matching the Core objects in `InfoTheory.Core` (`DMC`, `ProbDist`, `binaryEntropy`, `log2`,
`reliabilityFunction`, `randomCodingExponent`, `expurgatedExponent`, `bsc`, `bec`) and
importing `bhatt` from `InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real Filter Topology
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Logarithms, Binary Entropy, and Divergence -/

/-- Binary divergence `D₂(x ‖ y) = x log₂(x/y) + (1-x) log₂((1-x)/(1-y))`. -/
def D2 (x y : ℝ) : ℝ :=
  (if x ≤ 0 then 0 else x * log2 (x / y)) +
  (if 1 - x ≤ 0 then 0 else (1 - x) * log2 ((1 - x) / (1 - y)))

/-- Natural-log binary divergence `D_e(x ‖ y) = (ln 2) D₂(x ‖ y)`. -/
def De (x y : ℝ) : ℝ := Real.log 2 * D2 x y

lemma log2_pos_of_gt_one {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos one_lt_two)

lemma log2_neg_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : log2 x < 0 :=
  div_neg_of_neg_of_pos (Real.log_neg hx0 hx1) (Real.log_pos one_lt_two)

lemma log2_one : log2 1 = 0 := by simp [log2]

lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (ne_of_gt (Real.log_pos one_lt_two))

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx hy, sub_div]

lemma log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  unfold log2
  rw [Real.log_rpow hx, mul_div_assoc]

lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  unfold log2
  rw [Real.log_inv, neg_div]

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos one_lt_two).le

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (h : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx h) (Real.log_pos one_lt_two)

lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [Real.rpow_def_of_pos zero_lt_two, log2]
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [mul_div_cancel₀ _ hln2, Real.exp_log hx]

lemma log2_two_rpow (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := by
  rw [log2_rpow zero_lt_two, log2_two, mul_one]

lemma binaryEntropy_symm (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  unfold binaryEntropy
  rw [sub_sub_cancel, add_comm]

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  rw [← sub_zero (1 : ℝ), binaryEntropy_symm, binaryEntropy_zero]

lemma binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  unfold binaryEntropy negPLogP
  have h1 : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h2, ite_eq_right_iff.mpr (fun h => absurd h h1), one_div, log2_inv, log2_two]
  ring

lemma binaryEntropy_eq_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binaryEntropy x = -x * log2 x - (1 - x) * log2 (1 - x) := by
  unfold binaryEntropy negPLogP
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hx0)),
      ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith : 0 < 1 - x)))]
  ring

lemma binaryEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binaryEntropy x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp [binaryEntropy_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simp [binaryEntropy_one]
  rw [binaryEntropy_eq_of_mem_Ioo hx0' hx1']
  have h1 : log2 x < 0 := log2_neg_of_lt_one hx0' hx1'
  have h2 : log2 (1 - x) < 0 := log2_neg_of_lt_one (by linarith) (by linarith)
  nlinarith

lemma hasDerivAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (log2 ((1 - x) / x)) x := by
  have h_eq : binaryEntropy =ᶠ[𝓝 x] fun t => -t * log2 t - (1 - t) * log2 (1 - t) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact binaryEntropy_eq_of_mem_Ioo ht.1 ht.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have h1 : HasDerivAt (fun t => -t * log2 t) (-(log2 x) - 1 / Real.log 2) x := by
    have hd : HasDerivAt (fun t => -t * (Real.log t / Real.log 2))
        ((-1) * (Real.log x / Real.log 2) + (-x) * (x⁻¹ / Real.log 2)) x :=
      (hasDerivAt_id x).neg.mul ((Real.hasDerivAt_log (ne_of_gt hx0)).div_const (Real.log 2))
    refine hd.congr_deriv ?_
    unfold log2
    field_simp [ne_of_gt hx0, hln2]
    ring
  have h2 : HasDerivAt (fun t => (1 - t) * log2 (1 - t)) (-(log2 (1 - x)) - 1 / Real.log 2) x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun t => Real.log (1 - t) / Real.log 2)
        (((-1) / (1 - x)) / Real.log 2) x :=
      (hsub.log (by linarith : 1 - x ≠ 0)).div_const (Real.log 2)
    have hd := hsub.mul hlog
    refine hd.congr_deriv ?_
    unfold log2
    have h1x : 1 - x ≠ 0 := by linarith
    field_simp [h1x, hln2]
    ring
  convert h1.sub h2 using 1
  rw [log2_div (by linarith) (ne_of_gt hx0)]
  ring

lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  have hneg : Continuous negPLogP := by
    have h1 : negPLogP = fun p => -(Real.log 2)⁻¹ * (if p ≤ 0 then 0 else p * Real.log p) := by
      ext p
      unfold negPLogP log2
      split_ifs
      · ring
      · ring
    rw [h1]
    have hc : Continuous (fun p : ℝ => if p ≤ 0 then (0 : ℝ) else p * Real.log p) := by
      have heq : (fun p : ℝ => if p ≤ 0 then (0 : ℝ) else p * Real.log p) =
          fun p => (max p 0) * Real.log (max p 0) := by
        ext p
        by_cases hp : p ≤ 0
        · simp [hp]
        · have hp' : 0 < p := not_le.mp hp
          simp [hp, max_eq_left hp'.le]
      rw [heq]
      exact Real.continuous_mul_log.comp (continuous_id.max continuous_const)
    exact continuous_const.mul hc
  exact (hneg.add (hneg.comp (continuous_const.sub continuous_id))).continuousOn

lemma binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := by linarith [hx.2]
  rw [(hasDerivAt_binaryEntropy hx0 hx1).deriv]
  exact log2_pos_of_gt_one ((one_lt_div hx0).mpr (by linarith [hx.2]))

lemma binaryEntropy_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) continuousOn_binaryEntropy ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hd1 : deriv binaryEntropy =ᶠ[𝓝 x] fun t => log2 ((1 - t) / t) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact (hasDerivAt_binaryEntropy ht.1 ht.2).deriv
  have hd2 : HasDerivAt (fun t => log2 ((1 - t) / t))
      (-1 / (x * (1 - x) * Real.log 2)) x := by
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    have h1x : 1 - x ≠ 0 := by linarith
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hdiv : HasDerivAt (fun t => (1 - t) / t) (((-1) * x - (1 - x) * 1) / x ^ 2) x :=
      hsub.div (hasDerivAt_id x) hxne
    have hpos : (1 - x) / x ≠ 0 := div_ne_zero h1x hxne
    have hlog := (hdiv.log hpos).div_const (Real.log 2)
    refine hlog.congr_deriv ?_
    field_simp [hxne, h1x, hln2]
    ring
  have hdd : HasDerivAt (deriv binaryEntropy) (-1 / (x * (1 - x) * Real.log 2)) x :=
    hd2.congr_of_eventuallyEq hd1
  rw [Function.iterate_succ_apply', Function.iterate_one, hdd.deriv]
  have hden : 0 < x * (1 - x) * Real.log 2 := by
    have h1mx : 0 < 1 - x := by linarith
    have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  exact div_neg_of_neg_of_pos (by norm_num) hden

lemma binaryEntropy_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : binaryEntropy x ≤ 1 := by
  by_cases h : x ≤ 1 / 2
  · calc binaryEntropy x ≤ binaryEntropy (1 / 2) :=
          binaryEntropy_strictMonoOn.monotoneOn ⟨hx0, h⟩ ⟨by norm_num, le_rfl⟩ h
      _ = 1 := binaryEntropy_half
  · push Not at h
    rw [← binaryEntropy_symm]
    calc binaryEntropy (1 - x) ≤ binaryEntropy (1 / 2) :=
          binaryEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
      _ = 1 := binaryEntropy_half

/-! ### Gilbert–Varshamov Inverse Distance `δ_GV(R)` -/

/-- Gilbert–Varshamov distance `δ_GV(R) = h₂⁻¹(1 - R)`. -/
def dGV (R : ℝ) : ℝ := invBinaryEntropy (1 - R)

lemma invBinaryEntropy_mem_and_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < invBinaryEntropy y ∧ invBinaryEntropy y < 1 / 2 ∧ binaryEntropy (invBinaryEntropy y) = y := by
  have himg : y ∈ binaryEntropy '' Set.Icc 0 (1 / 2) := by
    have hsub := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num)))
    rw [binaryEntropy_zero, binaryEntropy_half] at hsub
    exact hsub ⟨hy0.le, hy1.le⟩
  obtain ⟨p, hp, hpeq⟩ := himg
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp.1 with rfl | h
    · rw [binaryEntropy_zero] at hpeq; linarith
    · exact h
  have hp1 : p < 1 / 2 := by
    rcases eq_or_lt_of_le hp.2 with rfl | h
    · rw [binaryEntropy_half] at hpeq; linarith
    · exact h
  have hsup : invBinaryEntropy y = p := by
    unfold invBinaryEntropy
    apply le_antisymm
    · refine csSup_le ⟨p, hp.1, hp.2, hpeq.le⟩ ?_
      rintro q ⟨hq0, hq1, hqy⟩
      by_contra hgt
      push Not at hgt
      have := binaryEntropy_strictMonoOn hp ⟨hq0, hq1⟩ hgt
      linarith
    · exact le_csSup ⟨1 / 2, fun q hq => hq.2.1⟩ ⟨hp.1, hp.2, hpeq.le⟩
  rw [hsup]
  exact ⟨hp0, hp1, hpeq⟩

lemma dGV_mem {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) : 0 < dGV R ∧ dGV R < 1 / 2 := by
  have := invBinaryEntropy_mem_and_eq (y := 1 - R) (by linarith) (by linarith)
  exact ⟨this.1, this.2.1⟩

lemma dGV_spec {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) : 1 - binaryEntropy (dGV R) = R := by
  unfold dGV
  have := (invBinaryEntropy_mem_and_eq (y := 1 - R) (by linarith) (by linarith)).2.2
  linarith

lemma dGV_eq_of_eq {R δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (h : 1 - binaryEntropy δ = R) :
    dGV R = δ := by
  have hR0 : 0 < R := by
    have : binaryEntropy δ < binaryEntropy (1 / 2) :=
      binaryEntropy_strictMonoOn ⟨hδ0.le, hδ1.le⟩ ⟨by norm_num, le_rfl⟩ hδ1
    rw [binaryEntropy_half] at this; linarith
  have hR1 : R < 1 := by
    have : binaryEntropy 0 < binaryEntropy δ :=
      binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hδ0.le, hδ1.le⟩ hδ0
    rw [binaryEntropy_zero] at this; linarith
  have hm := dGV_mem hR0 hR1
  have hs := dGV_spec hR0 hR1
  have hbe : binaryEntropy (dGV R) = binaryEntropy δ := by linarith
  exact binaryEntropy_strictMonoOn.injOn ⟨hm.1.le, hm.2.le⟩ ⟨hδ0.le, hδ1.le⟩ hbe

/-! ### Gallager Functions and Binary-Input DMC Parameters -/

/-- Gallager partition sum `Z(s, P; W) = ∑_y (∑_x P(x) W(y|x)^{1/s})^s`. -/
def gallagerZ {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (s : ℝ) (P : ProbDist α) : ℝ :=
  ∑ y : β, (∑ x : α, P.pmf x * (W.trans x y) ^ (1 / s)) ^ s

/-- Gallager's `E₀(ρ, P; W) = -log₂ Z(1 + ρ, P; W)`. -/
def gallagerE0 {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (ρ : ℝ) (P : ProbDist α) : ℝ :=
  -log2 (gallagerZ W (1 + ρ) P)

/-- Input-optimized Gallager function `A_W(ρ) = sup_P E₀(ρ, P; W)`. -/
def AW {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (ρ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ P : ProbDist α, v = gallagerE0 W ρ P }

/-- Sphere-packing exponent `E_sp(W, R) = sup_{ρ ≥ 0} {A_W(ρ) - ρ R}`. -/
def spherePackingExponent {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (R : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = AW W ρ - ρ * R }

/-- Combined Gallager achievability lower bound `L_W(R) = max(E_r(W, R), E_ex(W, R))`. -/
def LW {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (R : ℝ) : ℝ :=
  max (randomCodingExponent W R) (expurgatedExponent W R)

/-- Binary-input channel parameters derived from `z = bhatt W`. -/
def bParam (z : ℝ) : ℝ := -log2 z
def aParam (z : ℝ) : ℝ := 1 - log2 (1 + z)
def qParam (z : ℝ) : ℝ := z / (1 + z)
def sWParam (z : ℝ) : ℝ := 1 - binaryEntropy (qParam z)
def pMatched (z : ℝ) : ℝ := (1 - Real.sqrt (1 - z ^ 2)) / 2
def tauParam (v : ℝ) : ℝ := 1 / 2 - Real.sqrt (v * (1 - v))
def R1Param (z : ℝ) : ℝ := binaryEntropy (tauParam (qParam z))

/-- Predicate: binary-input DMC with distinct overlapping rows (`0 < bhatt W < 1`). -/
def DistinctOverlapping {β : Type*} [Fintype β] (W : DMC Bool β) : Prop :=
  0 < bhatt W ∧ bhatt W < 1

/-- The `ρ = 1` tilted output distribution `Q_Y^*(y) = (√P₀(y) + √P₁(y))² / (2(1+z))`. -/
def QYStar {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) : ℝ :=
  (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) ^ 2 / (2 * (1 + bhatt W))

/-- The `ρ = 1` tilted posterior `α(y) = √P₀(y) / (√P₀(y) + √P₁(y))` (0 if denominator is 0). -/
def alphaPost {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) : ℝ :=
  if Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y) = 0 then 0
  else Real.sqrt (W.trans false y) / (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y))

/-- The `ρ = 1` slope `t_W^* = 1 - E_{Q_Y^*}[h₂(α)]`. -/
def tWStar {β : Type*} [Fintype β] (W : DMC Bool β) : ℝ :=
  1 - ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y)

/-- Triple-overlap moment `A_s = ∑_y P₀(y)^{1-s} P₁(y)^s`. -/
def AsParam {β : Type*} [Fintype β] (W : DMC Bool β) (s : ℝ) : ℝ :=
  ∑ y : β, (W.trans false y) ^ (1 - s) * (W.trans true y) ^ s

/-- Triple-overlap parameters `a_W` and `κ_W = 2 - 3 a_W`. -/
def aWParam {β : Type*} [Fintype β] (W : DMC Bool β) : ℝ :=
  -log2 (max (AsParam W (1 / 3)) (AsParam W (2 / 3))) / (2 * bParam (bhatt W))

def kappaW {β : Type*} [Fintype β] (W : DMC Bool β) : ℝ :=
  2 - 3 * aWParam W

lemma QYStar_nonneg {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) : 0 ≤ QYStar W y := by
  unfold QYStar
  have hz := bhatt_nonneg W
  positivity

lemma QYStar_sum_one {β : Type*} [Fintype β] (W : DMC Bool β) : ∑ y : β, QYStar W y = 1 := by
  unfold QYStar
  rw [← Finset.sum_div]
  have hz : 2 * (1 + bhatt W) ≠ 0 := by have := bhatt_nonneg W; linarith
  rw [div_eq_one_iff_eq hz]
  have hsq : ∀ y : β, (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) ^ 2 =
      W.trans false y + W.trans true y + 2 * Real.sqrt (W.trans true y * W.trans false y) := by
    intro y
    have h0 := W.nonneg false y
    have h1 := W.nonneg true y
    rw [add_sq, Real.sq_sqrt h0, Real.sq_sqrt h1, mul_assoc, ← Real.sqrt_mul h0,
      mul_comm (W.trans false y)]
    ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, W.sum_one]
  unfold bhatt
  ring

lemma alphaPost_mem_Icc {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) :
    0 ≤ alphaPost W y ∧ alphaPost W y ≤ 1 := by
  unfold alphaPost
  split_ifs with h
  · constructor <;> norm_num
  · have h0 : 0 ≤ Real.sqrt (W.trans false y) := Real.sqrt_nonneg _
    have h1 : 0 ≤ Real.sqrt (W.trans true y) := Real.sqrt_nonneg _
    have hpos : 0 < Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y) :=
      lt_of_le_of_ne (by linarith) (Ne.symm h)
    exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩

lemma QYStar_mul_alpha_sq {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) :
    2 * (1 + bhatt W) * QYStar W y * (alphaPost W y) ^ 2 = W.trans false y := by
  unfold QYStar alphaPost
  have h1z : 1 + bhatt W ≠ 0 := by have := bhatt_nonneg W; linarith
  split_ifs with h
  · have h0 : Real.sqrt (W.trans false y) = 0 := by
      have := Real.sqrt_nonneg (W.trans false y)
      have := Real.sqrt_nonneg (W.trans true y)
      linarith
    have hf := (Real.sqrt_eq_zero (W.nonneg false y)).mp h0
    simp [hf]
  · field_simp [h1z, h]
    exact Real.sq_sqrt (W.nonneg false y)

lemma QYStar_mul_one_sub_alpha_sq {β : Type*} [Fintype β] (W : DMC Bool β) (y : β) :
    2 * (1 + bhatt W) * QYStar W y * (1 - alphaPost W y) ^ 2 = W.trans true y := by
  unfold QYStar alphaPost
  have h1z : 1 + bhatt W ≠ 0 := by have := bhatt_nonneg W; linarith
  split_ifs with h
  · have h0 : Real.sqrt (W.trans false y) = 0 := by
      have := Real.sqrt_nonneg (W.trans false y)
      have := Real.sqrt_nonneg (W.trans true y)
      linarith
    have h1 : Real.sqrt (W.trans true y) = 0 := by linarith
    have ht := (Real.sqrt_eq_zero (W.nonneg true y)).mp h1
    simp [h0, ht]
  · have h1ma : 1 - Real.sqrt (W.trans false y) /
        (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) =
        Real.sqrt (W.trans true y) /
        (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) := by
      field_simp [h]; ring
    rw [h1ma]
    field_simp [h1z, h]
    exact Real.sq_sqrt (W.nonneg true y)

lemma QYStar_alpha_mean {β : Type*} [Fintype β] (W : DMC Bool β) :
    ∑ y : β, QYStar W y * alphaPost W y = 1 / 2 := by
  have hz : 2 * (1 + bhatt W) ≠ 0 := by have := bhatt_nonneg W; linarith
  have h1z : 1 + bhatt W ≠ 0 := by have := bhatt_nonneg W; linarith
  have hterm : ∀ y : β, QYStar W y * alphaPost W y =
      (W.trans false y + Real.sqrt (W.trans true y * W.trans false y)) / (2 * (1 + bhatt W)) := by
    intro y
    unfold QYStar alphaPost
    split_ifs with h
    · have h0 : Real.sqrt (W.trans false y) = 0 := by
        have := Real.sqrt_nonneg (W.trans false y)
        have := Real.sqrt_nonneg (W.trans true y)
        linarith
      have hf := (Real.sqrt_eq_zero (W.nonneg false y)).mp h0
      simp [hf]
    · have hsq : Real.sqrt (W.trans false y) *
          (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) =
          W.trans false y + Real.sqrt (W.trans true y * W.trans false y) := by
        rw [mul_add, Real.mul_self_sqrt (W.nonneg false y), ← Real.sqrt_mul (W.nonneg false y),
          mul_comm (W.trans false y)]
      have h1 : (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y)) ^ 2 /
          (2 * (1 + bhatt W)) *
          (Real.sqrt (W.trans false y) / (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y))) =
          (Real.sqrt (W.trans false y) * (Real.sqrt (W.trans false y) + Real.sqrt (W.trans true y))) /
          (2 * (1 + bhatt W)) := by
        field_simp [h1z, h]
      rw [h1, hsq]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, W.sum_one]
  unfold bhatt
  field_simp [hz]

lemma QYStar_two_alpha_sub_one_mean {β : Type*} [Fintype β] (W : DMC Bool β) :
    ∑ y : β, QYStar W y * (2 * alphaPost W y - 1) = 0 := by
  have h1 := QYStar_alpha_mean W
  have h2 := QYStar_sum_one W
  have : ∑ y : β, QYStar W y * (2 * alphaPost W y - 1) =
      2 * (∑ y : β, QYStar W y * alphaPost W y) - ∑ y : β, QYStar W y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this, h1, h2]; ring

lemma QYStar_four_alpha_one_sub_alpha_mean {β : Type*} [Fintype β] (W : DMC Bool β) :
    ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) =
      2 * bhatt W / (1 + bhatt W) := by
  have hz : 2 * (1 + bhatt W) ≠ 0 := by have := bhatt_nonneg W; linarith
  have hterm : ∀ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) =
      2 * Real.sqrt (W.trans true y * W.trans false y) / (1 + bhatt W) := by
    intro y
    unfold QYStar alphaPost
    split_ifs with h
    · have h0 : Real.sqrt (W.trans false y) = 0 := by
        have := Real.sqrt_nonneg (W.trans false y)
        have := Real.sqrt_nonneg (W.trans true y)
        linarith
      have hf := (Real.sqrt_eq_zero (W.nonneg false y)).mp h0
      simp [hf]
    · have hprod : Real.sqrt (W.trans false y) * Real.sqrt (W.trans true y) =
          Real.sqrt (W.trans true y * W.trans false y) := by
        rw [← Real.sqrt_mul (W.nonneg false y), mul_comm]
      have h1 : 1 + bhatt W ≠ 0 := by have := bhatt_nonneg W; linarith
      field_simp [h, h1]
      nlinarith [hprod]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  rfl

/-! ### Operational Reliability Branches (`E_-`, `E_+`), List Decoding, and Distance Functions -/

/-- Lower reliability function `E_-(W, R)` (exact Core `reliabilityFunction`). -/
abbrev E_minus {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : DMC α β) (R : ℝ) : ℝ :=
  reliabilityFunction W R

/-- Upper reliability function `E_+(W, R)` (`limsup` exponent). -/
def E_plus {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : DMC α β) (R : ℝ) : ℝ :=
  sSup { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
    dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

/-- Average `L`-list decoding error of an `(n, M)` code with list decoder `dec : (Fin n → β) → Finset (Fin M)`. -/
def dmcListAvgError {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (n M : ℕ) (enc : Fin M → Fin n → α)
    (dec : (Fin n → β) → Finset (Fin M)) : ℝ :=
  if M = 0 then 0 else
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, ∑ y : Fin n → β,
        if m ∉ dec y then (W.power n).trans (enc m) y else 0

/-- Optimal `L`-list decoding error `P_{e, L}^*(W, C)` for a fixed code `C = enc`. -/
def dmcListMinError {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (n M L : ℕ) (enc : Fin M → Fin n → α) : ℝ :=
  sInf { e : ℝ | ∃ dec : (Fin n → β) → Finset (Fin M),
    (∀ y, (dec y).card ≤ L) ∧ e = dmcListAvgError W n M enc dec }

/-- Binary Hamming distance between length-`n` words. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Minimum pairwise Hamming distance of an indexed codebook `enc : Fin M → (Fin n → Bool)`. -/
def codeMinDist {n M : ℕ} (enc : Fin M → Fin n → Bool) : ℕ :=
  sInf { d : ℕ | ∃ i j : Fin M, i ≠ j ∧ d = hammingDist (enc i) (enc j) }

/-- Maximum minimum Hamming distance `D_n(M)` over all binary `(n, M)` codebooks. -/
def Dn (n M : ℕ) : ℕ :=
  sSup { d : ℕ | ∃ enc : Fin M → Fin n → Bool, d = codeMinDist enc }

/-- Lower asymptotic binary relative minimum distance `δ_-(R) = liminf_{n→∞} D_n(⌈2^{nR}⌉)/n`. -/
def delta_minus (R : ℝ) : ℝ :=
  sSup { δ : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) }

/-- Upper asymptotic binary relative minimum distance `δ_+(R) = limsup_{n→∞} D_n(⌈2^{nR}⌉)/n`. -/
def delta_plus (R : ℝ) : ℝ :=
  sSup { δ : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
    δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) }

/-- Gilbert–Varshamov gaps `Δ_-(R)` and `Δ_+(R)`. -/
def Delta_minus (R : ℝ) : ℝ := delta_minus R - dGV R
def Delta_plus (R : ℝ) : ℝ := delta_plus R - dGV R

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
