import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosterior

/-! Finite posterior moments under a Gaussian probe. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A finite second moment remains finite in every Gaussian posterior, because its
likelihood ratio relative to the input is bounded at each fixed observation. -/
theorem awgnPosterior_nsq_integrable {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) (a : V n)
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    Integrable (nsq : V n → ℝ) (awgnPosterior μ t a) := by
  let b := ENNReal.ofReal (gd 1 (0 : V n)) / awgnMargDensity μ t a
  have hb : b ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (awgnMargDensity_pos μ t a).ne'
  have hMax (z : V n) : gd 1 z ≤ gd 1 (0 : V n) := by
    unfold gd
    rw [nsq_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hn := nsq_nonneg z
    linarith
  have hD (z : V n) : awgnPosteriorRatio μ t a z ≤ b := by
    unfold awgnPosteriorRatio b
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hMax _)) _
  have hDom : awgnPosterior μ t a ≤ b • μ := by
    rw [awgnPosterior_apply, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ hD)
  exact (hSq.smul_measure hb).mono_measure hDom

/-- A posterior with finite squared norm retains a finite squared error about every
fixed center. -/
theorem awgnPosterior_centered_nsq_integrable {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) (a c : V n)
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    Integrable (fun z => nsq (z - c)) (awgnPosterior μ t a) := by
  have hDom := ((awgnPosterior_nsq_integrable μ t a hSq).const_mul 2).add (integrable_const (2 * nsq c))
  refine hDom.mono' (measurable_nsq.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), nsq_sub]
  have hNeg : -dot z c ≤ |dot z c| := neg_le_abs _
  have hAbs := abs_dot_le z c
  change nsq z - 2 * dot z c + nsq c ≤ 2 * nsq z + 2 * nsq c
  linarith

/-- Every posterior coordinate is integrable when the input has finite squared norm. -/
theorem awgnPosterior_coord_integrable {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) (a : V n) (i : Fin n)
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    Integrable (fun z : V n => z i) (awgnPosterior μ t a) := by
  have hBound := (integrable_const (1 : ℝ)).add (awgnPosterior_nsq_integrable μ t a hSq)
  refine hBound.mono' (measurable_pi_apply i).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hLe : z i ^ 2 ≤ nsq z := Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i)
  have hAbs : |z i| ≤ 1 + z i ^ 2 := by
    nlinarith [sq_nonneg (|z i| - 1 / 2), sq_abs (z i)]
  change ‖z i‖ ≤ 1 + nsq z
  rw [Real.norm_eq_abs]
  exact hAbs.trans (add_le_add_right hLe 1)

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
