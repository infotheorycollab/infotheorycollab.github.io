import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMovingCutoff

/-! Dependence of the two compression integrands on their limiting parameters. -/

noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The nonnegative left integrand in Theorem 4(a), inside its cutoff. -/
def compressionLhsIntegrand (u D2 δ d1 t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((u / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
    (δ + log ((1 + t) / (1 + t * d1))))

theorem compressionLhsIntegrand_measurable (u D2 δ d1 : ℝ) :
    Measurable (compressionLhsIntegrand u D2 δ d1) := by
  unfold compressionLhsIntegrand
  refine ENNReal.measurable_ofReal.comp (?_ : Measurable (fun t : ℝ => _))
  exact (((measurable_const.div (measurable_const.add measurable_id)).sub
      (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))).pow_const 2).div
    (measurable_const.add (Real.measurable_log.comp
      ((measurable_const.add measurable_id).div (measurable_const.add (measurable_id.mul measurable_const)))))

/-- Each positive source SNR is a continuity point in the four real
parameters, including zero excess distortion. -/
theorem compressionLhsIntegrand_tendsto {A : Type*} {l : Filter A}
    {uSeq DSeq δSeq dSeq : A → ℝ} {u D2 δ d1 t : ℝ}
    (hu : Tendsto uSeq l (𝓝 u)) (hD : Tendsto DSeq l (𝓝 D2))
    (hδ : Tendsto δSeq l (𝓝 δ)) (hd : Tendsto dSeq l (𝓝 d1))
    (hD₂ : 0 < D2) (hd₀ : 0 < d1) (hd₁ : d1 < 1) (hδ₀ : 0 ≤ δ) (ht : 0 < t) :
    Tendsto (fun m => compressionLhsIntegrand (uSeq m) (DSeq m) (δSeq m) (dSeq m) t) l
      (𝓝 (compressionLhsIntegrand u D2 δ d1 t)) := by
  have htD : 0 < 1 + t * D2 := by positivity
  have htd : 0 < 1 + t * d1 := by positivity
  have hnum := ((hu.div_const (1 + t)).sub
    (hD.div (tendsto_const_nhds.add (hD.const_mul t)) htD.ne')).pow 2
  have hlog : Tendsto (fun m => log ((1 + t) / (1 + t * dSeq m))) l
      (𝓝 (log ((1 + t) / (1 + t * d1)))) :=
    (Real.continuousAt_log (by positivity : (1 + t) / (1 + t * d1) ≠ 0)).tendsto.comp
      (tendsto_const_nhds.div (tendsto_const_nhds.add (hd.const_mul t)) htd.ne')
  have hDen : δ + log ((1 + t) / (1 + t * d1)) ≠ 0 :=
    (add_pos_of_nonneg_of_pos hδ₀ (log_ratio_pos hd₀ hd₁ ht)).ne'
  unfold compressionLhsIntegrand
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.div (hδ.add hlog) hDen)

/-- The cutoff is continuous while the target distortion is positive and
the endpoint upper envelope stays strictly below one. -/
theorem compressionCutoff_tendsto {A : Type*} {l : Filter A}
    {uSeq DSeq : A → ℝ} {u D2 : ℝ} (hu : Tendsto uSeq l (𝓝 u))
    (hD : Tendsto DSeq l (𝓝 D2)) (hD₂ : 0 < D2) (hu₁ : u < 1) :
    Tendsto (fun m => Tstar (uSeq m) (DSeq m)) l (𝓝 (Tstar u D2)) := by
  unfold Tstar
  exact (hu.sub hD).div (hD.mul (tendsto_const_nhds.sub hu))
    (mul_pos hD₂ (sub_pos.mpr hu₁)).ne'

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
