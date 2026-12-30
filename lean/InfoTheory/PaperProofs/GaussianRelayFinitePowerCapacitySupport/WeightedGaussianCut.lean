import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalRelayCut
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ResidualPower

/-! Bounding the two cuts by the weighted Gaussian objective at one correlation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

private theorem nat_rate (q : ℝ) : 1 / 2 * Real.log (1 + q) = gaussianRate q * Real.log 2 := by
  unfold gaussianRate
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp

theorem weighted_rate_nonnegative {a s P w : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ weightedGaussianRate a s P w ρ := by
  have hq {q : ℝ} (h : 0 ≤ q) : 0 ≤ gaussianRate q :=
    div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hw.2) (hq (mul_nonneg (destinationSnr_nonneg hs hρ.1) hP)))
    (mul_nonneg hw.1 (hq (mul_nonneg (relaySnr_nonneg a hρ) hP)))

private theorem weighted_rate_bound {a s P w ρ m r : ℝ}
    (hs : 0 ≤ s) (hP : 0 ≤ P) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hm' : m ≤ destinationSnr s ρ * P) (hr' : r ≤ relaySnr a ρ * P) :
    ENNReal.ofReal (1-w) * ENNReal.ofReal (1/2 * Real.log (1+m)) +
      ENNReal.ofReal w * ENNReal.ofReal (1/2 * Real.log (1+r)) ≤
      ENNReal.ofReal (weightedCutRate a s P w * Real.log 2) := by
  have hw' := sub_nonneg.mpr hw.2
  have hpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← ENNReal.ofReal_mul hw', ← ENNReal.ofReal_mul hw.1,
    ← ENNReal.ofReal_add (mul_nonneg hw' (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
      (mul_nonneg hw.1 (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))),
    nat_rate, nat_rate, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hpos
  exact (add_le_add (mul_le_mul_of_nonneg_left (gaussianRate_mono hm hm') hw')
    (mul_le_mul_of_nonneg_left (gaussianRate_mono hr hr') hw.1)).trans
      (weighted_gaussian_le_weighted_cut hs hP hw hρ)

theorem weighted_gaussian_information {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x r n z : Ω → ℝ)
    (hx : Measurable x) (hr : Measurable r) (hn : Measurable n) (hz : Measurable z)
    (hiN : IndepFun (fun p ↦ (x p,r p)) n μ) (hN : μ.map n = gaussianReal 0 1)
    (hiZ : IndepFun (fun p ↦ (x p,r p)) z μ) (hZ : μ.map z = gaussianReal 0 1)
    {a b P R w : ℝ} (hb : 0 ≤ b) (hP : 0 < P) (hR : 0 ≤ R)
    (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hxi : Integrable (fun p ↦ (x p)^2) μ) (hxp : (∫ p, x p ^ 2 ∂μ) ≤ P)
    (hri : Integrable (fun p ↦ (r p)^2) μ) (hrp : (∫ p, r p ^ 2 ∂μ) ≤ R)
    (hY : Integrable (fun p ↦ (a*x p + n p)^2) μ) :
    ENNReal.ofReal (1-w) * mutualInformation μ (fun p ↦ (x p,r p)) (fun p ↦ x p + b*r p + z p) +
      ENNReal.ofReal w * conditionalMutualInformation μ x (fun p ↦ a*x p + n p) r ≤
      ENNReal.ofReal (weightedCutRate a (relayStrength b P R) P w * Real.log 2) := by
  obtain ⟨ρ,hρ,t,hmi,hmp,hsi,hsp⟩ := residual_power_bounds (a := a) μ x r hb hP hR hx hr hxi hxp hri hrp
  have hM := mutualInformation_le_gaussian_second_moment μ (fun p ↦ (x p,r p)) z
    (fun u ↦ u.1 + b*u.2) (hx.prodMk hr) hz (by fun_prop) hiZ hZ hmi
  have hC := conditional_relay_cut μ x r n hx hr hn hiN hN a t hY hsi
  refine (add_le_add (mul_le_mul_right hM _) (mul_le_mul_right hC _)).trans ?_
  exact weighted_rate_bound (mul_nonneg hb (Real.sqrt_nonneg _)) hP.le hw hρ
    (integral_nonneg (fun _ ↦ sq_nonneg _)) (integral_nonneg (fun _ ↦ sq_nonneg _)) hmp hsp

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
