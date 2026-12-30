import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw

/-! Conditional relay entropy and Gaussian transport under an arbitrary finite prior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private theorem prior_relayNoise_preserving (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    MeasurePreserving (fun p : Fin M × V n × V n => p.2.1) (priorLaw n π) (gam n 1) :=
  (measurePreserving_fst (μ := gam n 1) (ν := gam n 1)).comp
    (measurePreserving_snd (μ := π) (ν := (gam n 1).prod (gam n 1)))

private theorem prior_relayNoiseLog_integrable (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    Integrable (fun p : Fin M × V n × V n => Real.log (gd 1 p.2.1)) (priorLaw n π) := by
  have h : Integrable (fun z : V n => Real.log (gd 1 z)) (gam n 1) := by
    simp_rw [log_gd_one]
    exact (integrable_const _).sub (integrable_nsq_gam_one.div_const 2)
  exact (prior_relayNoise_preserving π).integrable_comp_of_integrable h

private theorem relaySliceLog_ae_eq_prior [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (fun p => Real.log (c.relaySliceDensity S p.1 (c.J S p) (c.Z S p))) =ᵐ[priorLaw n π]
      fun p => Real.log (gd 1 p.2.1) - Real.log (c.relayIndexMass S (c.J S p) p.1) := by
  have hQ := c.isPost_relayIndexMass_prior S π
  filter_upwards [hQ.pos_ae (c.measurable_J S) measurable_fst] with p hp
  have hz : c.Z S p - Real.sqrt S • c.x p.1 = p.2.1 := by simp [RelayCode.Z]
  simp only [relaySliceDensity, hp.ne', ↓reduceIte, show c.f (c.Z S p) = c.J S p from rfl, hz]
  exact Real.log_div (gd_pos zero_lt_one _).ne' hp.ne'

/-- The conditional relay log-density is integrable under every finite input prior. -/
theorem relaySliceLog_integrable_prior [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    Integrable (fun p => Real.log (c.relaySliceDensity S p.1 (c.J S p) (c.Z S p))) (priorLaw n π) := by
  have hIndex := (c.isPost_relayIndexMass_prior S π).integrable_log (c.measurable_J S) measurable_fst
  exact ((prior_relayNoiseLog_integrable π).sub hIndex).congr (c.relaySliceLog_ae_eq_prior S π).symm

/-- The entropy of the relay cell equals Gaussian noise entropy minus relay-index entropy. -/
theorem relaySliceEntropy_eq_prior [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    -(∫ p, Real.log (c.relaySliceDensity S p.1 (c.J S p) (c.Z S p)) ∂(priorLaw n π)) =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        condEnt (priorLaw n π) (c.J S) Prod.fst := by
  let μ := priorLaw n π
  let q := c.relayIndexMass S
  have hQ := c.isPost_relayIndexMass_prior S π
  have hN := prior_relayNoise_preserving (n := n) π
  have hgd := prior_relayNoiseLog_integrable (n := n) π
  have hq := hQ.integrable_log (c.measurable_J S) measurable_fst
  have hEnt : condEnt μ (c.J S) Prod.fst = -∫ p, Real.log (q (c.J S p) p.1) ∂μ :=
    condEnt_eq_log_of_isPost (c.measurable_J S) measurable_fst hQ
  have hI : (∫ p, Real.log (gd 1 (p.2.1 : V n)) ∂μ) =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
    calc
      _ = ∫ z : V n, Real.log (gd 1 z) ∂(gam n 1) := by
        rw [← hN.map_eq]
        exact (integral_map hN.measurable.aemeasurable (measurable_gd 1).log.aestronglyMeasurable).symm
      _ = _ := by
        simp_rw [log_gd_one]
        rw [integral_sub (integrable_const _) (integrable_nsq_gam_one.div_const _),
          integral_const, probReal_univ, one_smul, integral_div, integral_nsq_gam_one,
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        ring
  change -(∫ p, Real.log (c.relaySliceDensity S p.1 (c.J S p) (c.Z S p)) ∂μ) = _
  rw [integral_congr_ae (c.relaySliceLog_ae_eq_prior S π), integral_sub hgd hq, hI, hEnt]
  ring

/-- The relay observation has a finite second moment under every finite prior. -/
theorem relay_output_sq_integrable_prior [NeZero M] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    Integrable (fun p => nsq (c.Z S p)) (priorLaw n π) := by
  let μ := priorLaw n π
  let X (p : Fin M × V n × V n) := Real.sqrt S • c.x p.1
  have hX : Measurable X := (measurable_const (a := Real.sqrt S)).smul
    ((measurable_of_finite c.x).comp measurable_fst)
  have iX : Integrable (fun p => nsq (X p)) μ := by
    refine (integrable_const ((Real.sqrt S) ^ 2 * (n : ℝ))).mono'
      (measurable_nsq.comp hX).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    change nsq (Real.sqrt S • c.x p.1) ≤ _
    rw [nsq_smul]
    exact mul_le_mul_of_nonneg_left (c.hpow _) (sq_nonneg _)
  have iN := (prior_relayNoise_preserving (n := n) π).integrable_comp_of_integrable integrable_nsq_gam_one
  refine ((iX.add iN).const_mul 2).mono'
    (measurable_nsq.comp (c.measurable_Z S)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  have h := nsq_nonneg (X p - p.2.1)
  rw [nsq_sub] at h
  change nsq (X p + p.2.1) ≤ 2 * (nsq (X p) + nsq p.2.1)
  rw [nsq_add]
  linarith

/-- Conditional Gaussian transport gives a coupling at the relay entropy-power bound
under every finite input prior. -/
theorem relaySlice_gaussian_coupling_prior [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    ∃ (η : Kernel ((Fin M × Fin K) × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
      Real.exp (-(condEnt (priorLaw n π) (c.J S) Prod.fst / (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((ρ ⊗ₘ κ) ⊗ₘ η) := by
  let μ := priorLaw n π
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  let U (p : Fin M × V n × V n) := (T p, c.Z S p)
  let ρ := μ.map T
  let κ := c.relaySliceKernel S
  let d (f : Fin M × Fin K) (z : V n) := c.relaySliceDensity S f.1 f.2 z
  have hU : Measurable U := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hMap : μ.map U = ρ ⊗ₘ κ := c.relaySlice_jointLaw_prior S π
  have hMeas : Measurable (Function.uncurry d) :=
    measurable_from_prod_countable_right (f := Function.uncurry d) fun f =>
      c.measurable_relaySliceDensity S f.1 f.2
  have hNonneg (f : Fin M × Fin K) (z : V n) : 0 ≤ d f z := by
    unfold d relaySliceDensity
    split_ifs
    · exact (gd_pos zero_lt_one _).le
    · exact div_nonneg (gd_pos zero_lt_one _).le measureReal_nonneg
    · exact le_rfl
  have hκ (f : Fin M × Fin K) : κ f = volume.withDensity (fun z => ENNReal.ofReal (d f z)) := rfl
  have hSq : Integrable (fun z : (Fin M × Fin K) × V n => nsq z.2) (ρ ⊗ₘ κ) := by
    rw [← hMap]
    exact (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable hU.aemeasurable).2
      (c.relay_output_sq_integrable_prior S π)
  have hLogMeas : Measurable (fun z : (Fin M × Fin K) × V n => Real.log (d z.1 z.2)) := hMeas.log
  have hLog : Integrable (fun z : (Fin M × Fin K) × V n => Real.log (d z.1 z.2)) (ρ ⊗ₘ κ) := by
    rw [← hMap]
    exact (integrable_map_measure hLogMeas.aestronglyMeasurable hU.aemeasurable).2 (c.relaySliceLog_integrable_prior S π)
  obtain ⟨η, hη, hLaw, hCorr⟩ := lemma_1_conditional hCT hn ρ κ hMeas hNonneg hκ hSq hLog
  have hIntegral : (∫ v, Real.log (d v.1 v.2) ∂(ρ ⊗ₘ κ)) =
      ∫ p, Real.log (c.relaySliceDensity S p.1 (c.J S p) (c.Z S p)) ∂μ := by
    rw [← hMap, integral_map hU.aemeasurable hLogMeas.aestronglyMeasurable]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hEntropy : -(1 / (n : ℝ)) * (∫ v, Real.log (d v.1 v.2) ∂(ρ ⊗ₘ κ)) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - condEnt μ (c.J S) Prod.fst / (n : ℝ) := by
    rw [hIntegral, neg_mul, ← mul_neg, c.relaySliceEntropy_eq_prior S π]
    field_simp [hn0]
    ring
  have hpos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hSqrt : Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) =
      Real.sqrt (2 * Real.pi * Real.exp 1) := by
    rw [show (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) =
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1)) by rw [Real.log_sqrt hpos.le]; ring,
      Real.exp_log (Real.sqrt_pos.mpr hpos)]
  rw [hEntropy, sub_eq_add_neg, Real.exp_add, hSqrt, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hpos).ne'] at hCorr
  exact ⟨η, hη, hLaw, hCorr⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
