import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzScalarLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Rates and Gaussian test-channel variance for the expansion corner. -/

noncomputable section

open InfoTheory Real Filter Set
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

theorem gaussianWzInnovation_physical {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    (gaussianWzInnovation (N / P).toNNReal : ℝ) = N / (P + N) := by
  rw [gaussianWzInnovation, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (div_nonneg hN.le hP.le)]
  field_simp [(add_pos hP hN).ne', hP.ne']
  <;> ring

/-- The test-channel rate and distortion can both be given strictly positive
slack while keeping the digital transport rate below physical capacity. -/
theorem exists_gaussianRefinement_parameters {P N b D : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hb : 1 < b) (hD : p2pLimit P N b < D) :
    ∃ (τ : ℝ≥0) (rateS rateC : ℝ),
      0 < τ ∧ 0 < rateS ∧ 0 < rateC ∧ rateC < awgnCapacityFormula P N ∧
      rateS < (b - 1) * rateC ∧
      (1 / 2 : ℝ) * log2 (1 + (gaussianWzInnovation (N / P).toNNReal : ℝ) / (τ : ℝ)) < rateS ∧
      (gaussianWzInnovation (N / P).toNNReal : ℝ) * (τ : ℝ) /
        ((gaussianWzInnovation (N / P).toNNReal : ℝ) + (τ : ℝ)) < D := by
  let α := 1 + P / N
  let d := N / (P + N)
  let cap := awgnCapacityFormula P N
  let R := (b - 1) * cap
  let Q (rate : ℝ) := (2 : ℝ) ^ (2 * rate)
  let Δ (rate : ℝ) := d / Q rate
  have hα : 1 < α := by dsimp [α]; linarith [div_pos hP hN]
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hd : 0 < d := div_pos hN (add_pos hP hN)
  have hcap : 0 < cap := by
    change 0 < (1 / 2 : ℝ) * (log α / log 2)
    exact mul_pos (by norm_num) (div_pos (log_pos hα) (log_pos (by norm_num)))
  have hR : 0 < R := mul_pos (sub_pos.mpr hb) hcap
  have hdα : d = α⁻¹ := by
    dsimp only [d, α]
    field_simp [hN.ne', (add_pos hP hN).ne']
    <;> ring
  have hCapPow : (2 : ℝ) ^ (2 * cap) = α := by
    change (2 : ℝ) ^ (2 * ((1 / 2 : ℝ) * logb 2 α)) = α
    rw [show 2 * ((1 / 2 : ℝ) * logb 2 α) = logb 2 α by ring]
    exact rpow_logb (by norm_num) (by norm_num) hα₀
  have hQ (rate : ℝ) : 0 < Q rate := rpow_pos_of_pos (by norm_num) _
  have hΔ (rate : ℝ) : ContinuousAt Δ rate :=
    continuousAt_const.div (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
      (Or.inl (by norm_num))) (hQ rate).ne'
  have hEnd : Δ R = p2pLimit P N b := by
    change d / (2 : ℝ) ^ (2 * ((b - 1) * cap)) = α ^ (-b)
    rw [show 2 * ((b - 1) * cap) = (2 * cap) * (b - 1) by ring,
      rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hCapPow, hdα, ← rpow_neg_one α,
      div_eq_mul_inv, ← rpow_neg hα₀.le, ← rpow_add hα₀]
    congr 1
    ring
  have hEv : ∀ᶠ r in 𝓝[<] R, Δ r < D :=
    ((hΔ R).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show Δ R < D by rwa [hEnd]))
  have hNear : ∀ᶠ r in 𝓝[<] R, r ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
  obtain ⟨r, hr, hrD⟩ := (hNear.and hEv).exists
  let τ := (d / (Q r - 1)).toNNReal
  have hQr : 1 < Q r := one_lt_rpow (by norm_num) (mul_pos (by norm_num) hr.1)
  have hτ : 0 < d / (Q r - 1) := div_pos hd (sub_pos.mpr hQr)
  have hτR : (τ : ℝ) = d / (Q r - 1) := Real.coe_toNNReal _ hτ.le
  have hRateTest : (1 / 2 : ℝ) * log2 (1 + d / (τ : ℝ)) = r := by
    have hExpr : 1 + d / (τ : ℝ) = Q r := by
      rw [hτR]
      field_simp [hd.ne', (sub_pos.mpr hQr).ne']
      <;> ring
    rw [hExpr]
    change (1 / 2 : ℝ) * logb 2 ((2 : ℝ) ^ (2 * r)) = r
    rw [logb_rpow (by norm_num) (by norm_num)]
    ring
  have hTestRisk : d * (τ : ℝ) / (d + (τ : ℝ)) = Δ r := by
    rw [hτR]
    dsimp only [Δ]
    field_simp [hd.ne', (sub_pos.mpr hQr).ne', (hQ r).ne',
      (add_pos hd hτ).ne']
    <;> ring
  let rateC := (r / (b - 1) + cap) / 2
  have hMargin : r / (b - 1) < cap := by
    apply (div_lt_iff₀ (sub_pos.mpr hb)).mpr
    simpa only [R, mul_comm] using hr.2
  have hC₀ : 0 < rateC := by
    dsimp only [rateC]
    exact div_pos (add_pos (div_pos hr.1 (sub_pos.mpr hb)) hcap) (by norm_num)
  have hC : rateC < cap := by dsimp only [rateC]; linarith
  have hrC : r < (b - 1) * rateC := by
    rw [mul_comm (b - 1) rateC]
    apply (div_lt_iff₀ (sub_pos.mpr hb)).mp
    dsimp only [rateC]
    linarith
  let rateS := (r + (b - 1) * rateC) / 2
  have hS₀ : 0 < rateS := by dsimp only [rateS]; linarith [hr.1]
  rw [gaussianWzInnovation_physical hP hN]
  have hτPos : 0 < (τ : ℝ) := by rwa [hτR]
  refine ⟨τ, rateS, rateC, by exact_mod_cast hτPos, hS₀, hC₀, hC, ?_, ?_, ?_⟩
  · dsimp only [rateS]; linarith
  · rw [hRateTest]; dsimp only [rateS]; linarith
  · rwa [hTestRisk]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
