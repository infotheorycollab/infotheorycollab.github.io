import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevInterval
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.LongTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgatedGain

/-! The endpoint-to-interval implication in Burnashev (2015), §3.
The lower endpoint comparison is an explicit hypothesis of the reduction. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology Set
noncomputable section

variable {p R T : ℝ}

theorem critical_intercept (hp : 0 < p ∧ p < 1/2) :
    bernCost (criticalBias p) p = randomIntercept p - criticalRate p := by
  let x := criticalBias p
  let d := shellDistance p
  let z := 1+2*sqrt (p*(1-p))
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  have hz : 0 < z := by unfold z; positivity
  have hd : 1-d = z⁻¹ := by
    unfold d shellDistance z
    field_simp
    <;> ring
  have he : p*(1-d) = x^2 := (critical_parameters hp).2.2.2
  have hf : (1-p)*(1-d) = (1-x)^2 := by
    have hg : d = 2*x*(1-x) := (critical_parameters hp).2.2.1
    linarith only [he,hg]
  rw [hd] at he hf
  have ha := congrArg log he
  have hb := congrArg log hf
  rw [log_mul hp'.ne' (inv_ne_zero hz.ne'),log_inv,log_pow] at ha
  rw [log_mul hq.ne' (inv_ne_zero hz.ne'),log_inv,log_pow] at hb
  norm_num at ha hb
  change bernCost x p = log 2-log z - (log 2-binEntropy x)
  unfold bernCost binEntropy
  simp only [log_inv]
  linear_combination -x*ha - (1-x)*hb

/-- Any positive-rate anchor on the random-coding line extends to the
critical rate. This concerns the limsup exponent at the fair-echo channel. -/
theorem line_extension (hp : 0 < p ∧ p < 1/2) (hT : 0 < T)
    (hR : T ≤ R ∧ R ≤ criticalRate p)
    (h : upperExponent p (1/2) (rateMessages T) ≤ randomIntercept p - T) :
    upperExponent p (1/2) (rateMessages R) ≤ randomIntercept p - R := by
  rcases hR.1.eq_or_lt with ht|ht
  · rwa [← ht]
  have hR₀ := hT.trans ht
  let a := (R-T)/(criticalRate p-T)
  have h₀ := sub_pos.mpr (ht.trans_le hR.2)
  have ha : 0 < a := div_pos (sub_pos.mpr ht) h₀
  have ha' : a ≤ 1 := (div_le_iff₀ h₀).mpr (by linarith [hR.2])
  have hs : a*criticalRate p+(1-a)*T = R := by
    have hf : a*(criticalRate p-T) = R-T := div_mul_cancel₀ _ h₀.ne'
    linarith
  let x := criticalBias p
  let U := upperExponent p (1/2) (rateMessages T)
  have hx : 0 < x ∧ x < 1/2 := (critical_bias_slope hp).1
  have he : upperExponent p (1/2) (rateMessages R) ≤ a*bernCost x p+(1-a)*U := by
    have hf : Continuous (fun t => a*bernCost t p+(1-a)*U) :=
      (continuous_const.mul (cost_continuous p)).add continuous_const
    apply ge_of_tendsto (hf.continuousWithinAt (s:=Ioi x) (x:=x)).tendsto
    have hi : Iio ((1:ℝ)/2) ∈ 𝓝[>] x := nhdsWithin_le_nhds (Iio_mem_nhds hx.2)
    filter_upwards [eventually_mem_nhdsWithin,hi] with t ht₁ ht₂
    have ht' : x < t := ht₁
    have hu : t < 1/2 := ht₂
    have hv : 0 < t ∧ t < 1 := ⟨hx.1.trans ht',by linarith⟩
    have hg : gvRate t < criticalRate p := gv_strict hx.1 ht' hu.le
    have hc : a*gvRate t+(1-a)*T < R := by linarith only [hs,mul_lt_mul_of_pos_left hg ha]
    rcases ha'.eq_or_lt with ha₁|ha₁
    · rw [ha₁] at hc ⊢
      simpa using closed_tilt hp (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1/2) hR₀ hv
        (show gvRate t < R by simpa using hc)
    exact long_inside hp (by norm_num) hT ⟨ha,ha₁⟩ hR₀ hv hc
  refine he.trans ?_
  change a*bernCost (criticalBias p) p+(1-a)*upperExponent p (1/2) (rateMessages T) ≤ _
  rw [critical_intercept hp]
  linarith only [hs,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha')]

theorem threshold_from_endpoint (hp : 0 < p ∧ p < 1/2)
    (hR : R ∈ Ico (burnashevRate p) (criticalRate p))
    (h : upperExponent p (1/2) (rateMessages (burnashevRate p)) ≤
      randomIntercept p - burnashevRate p) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) :=
  threshold_from_comparison hp ((burnashev_positive hp).trans_le hR.1) hR.2
    (line_extension hp (burnashev_positive hp) ⟨hR.1,hR.2.le⟩ h)

end
open Lean Elab Command in
run_cmd do
  for result in #[``critical_intercept,``line_extension,``threshold_from_endpoint] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
