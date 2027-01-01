import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DeterminantTails
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianQR

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The inverse-moment and lower-tail inequalities for the real Gaussian determinant. -/
theorem real_gaussian_det_tails {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {d : ℕ} (hd : 1 ≤ d) (b : OrthonormalBasis (Fin d) ℝ E) {η : ℝ} (hη : 0 < η) :
    let μ := Measure.pi (fun _ : Fin d => stdGaussian E)
    (∫⁻ f, ENNReal.ofReal (|b.toBasis.det f| ^ (-(1 / 2 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (5 / 4 : ℝ)) ∧
    μ {f | |b.toBasis.det f| < Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * d / 4))) := by
  intro μ
  let g (f : Fin d → E) := (b.toBasis.det f) ^ 2
  let p (w : Fin d → ℝ) := ∏ j, w j
  let γ (j : Fin d) := gammaMeasure (((j.val + 1 : ℕ) : ℝ) / 2) (1 / 2)
  let ν := Measure.pi γ
  haveI (j : Fin d) : IsProbabilityMeasure (γ j) := isProbabilityMeasure_gammaMeasure (by
    change 0 < (((j.val + 1 : ℕ) : ℝ) / 2)
    positivity) (by norm_num)
  have hμ : μ.map g = ν.map p := real_gaussian_det_sq_law b
  have hp : Measurable p := by fun_prop
  have hg : Measurable g := by
    have heq : g = fun f => ∏ j, ‖gramSchmidt ℝ f j‖ ^ 2 := by
      funext f
      have H := norm_det_eq_prod_gramSchmidt b f
      simp only [Real.norm_eq_abs] at H
      change (b.toBasis.det f) ^ 2 = _
      rw [← sq_abs, H, Finset.prod_pow]
    rw [heq]
    exact Finset.measurable_prod _ fun j _ => (measurable_gramSchmidt_fin j).norm.pow_const 2
  have h := real_det_product_tail hd hη
  have hpos : ∀ᵐ w ∂ν, ∀ j, 0 < w j := by
    rw [ae_all_iff]
    intro j
    have hmap := (measurePreserving_eval γ j).map_eq
    have hz : γ j (Iic 0) = 0 := by
      dsimp only [γ]
      rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
        setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
        lintegral_zero]
    have H : ∀ᵐ x ∂(ν.map (Function.eval j)), 0 < x := by
      rw [hmap, ae_iff]
      simp only [not_lt]
      exact hz
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  constructor
  · let k (y : ℝ) := ENNReal.ofReal (y ^ (-(1 / 4 : ℝ)))
    have hk : Measurable k := by unfold k; fun_prop
    have heq (f : Fin d → E) : |b.toBasis.det f| ^ (-(1 / 2 : ℝ)) = (g f) ^ (-(1 / 4 : ℝ)) := by
      change _ = ((b.toBasis.det f) ^ 2) ^ (-(1 / 4 : ℝ))
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    simp_rw [heq]
    change ∫⁻ f, k (g f) ∂μ ≤ _
    rw [← lintegral_map hk hg, hμ, lintegral_map hk hp]
    exact h.1
  · let u : ℝ := Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)
    have hu : 0 ≤ u := by positivity
    have hsq : u ^ 2 = (Nat.factorial d : ℝ) * Real.exp (-(η * d)) := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (by positivity), pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    have hsplit : {f | |b.toBasis.det f| < u} = g ⁻¹' Iio (u ^ 2) := by
      ext f
      change |b.toBasis.det f| < u ↔ (b.toBasis.det f) ^ 2 < u ^ 2
      rw [← sq_abs]
      exact (sq_lt_sq₀ (abs_nonneg _) hu).symm
    change μ {f | |b.toBasis.det f| < u} ≤ _
    rw [hsplit, ← Measure.map_apply hg measurableSet_Iio, hμ, Measure.map_apply hp measurableSet_Iio, hsq]
    have hSet : p ⁻¹' Iio ((Nat.factorial d : ℝ) * Real.exp (-(η * d))) =ᵐ[ν]
        {w | (∀ j, 0 < w j) ∧ ∏ j, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} := by
      filter_upwards [hpos] with w hw
      simp [hw, p]
    rw [measure_congr hSet]
    exact h.2

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
