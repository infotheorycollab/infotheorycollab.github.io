import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.CouplingAndDeficit

/-! The centered fresh innovation has the required signal correlation. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A fresh standard Gaussian contributes zero cross-correlation, so the
correlation of a centered input with its new observation is its scaled power. -/
theorem relayProbeInnovation_signal_correlation {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → V n}
    (hX : Measurable X) (hSq : Integrable (fun p => nsq (X p)) μ) (u : ℝ) :
    (∫ p : Ω × V n, dot (X p.1) (u • X p.1 + p.2) ∂(μ.prod (gam n 1))) =
      u * ∫ p, nsq (X p) ∂μ := by
  let γ := gam n 1
  let ζ := μ.prod γ
  let A (p : Ω × V n) := nsq (X p.1)
  let B (p : Ω × V n) := nsq p.2
  let C (p : Ω × V n) := dot (X p.1) p.2
  have iA : Integrable A ζ := hSq.comp_fst γ
  have iB : Integrable B ζ := integrable_nsq_gam_one.comp_snd μ
  have hC : Measurable C := measurable_dot.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  have iC : Integrable C ζ := ((iA.add iB).div_const 2).mono'
    hC.aestronglyMeasurable (ae_of_all _ fun p => abs_dot_le (X p.1) p.2)
  have hDot (x : V n) : dot x x = nsq x := by simp only [dot, nsq, pow_two]
  have eC : ∫ p, C p ∂ζ = 0 := by
    rw [integral_prod _ iC]
    simp [C, γ, integral_dot_const_gam_one]
  have eA : ∫ p, A p ∂ζ = ∫ p, nsq (X p) ∂μ := by
    rw [integral_prod _ iA]
    simp [A]
  have hSum : (fun p : Ω × V n => dot (X p.1) (u • X p.1 + p.2)) =
      (fun p => u * A p) + C := by
    funext p
    simp only [Pi.add_apply, A, C, dot_add_right, dot_smul_right, hDot]
  rw [hSum, integral_add' (iA.const_mul u) iC, integral_const_mul, eA, eC, add_zero]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
