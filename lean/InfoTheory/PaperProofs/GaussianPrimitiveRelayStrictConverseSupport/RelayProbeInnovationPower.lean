import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation

/-! The relative-entropy cost of a fresh Gaussian observation on the underlying space. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The full joint divergence of a fresh standard Gaussian observation relative to
the original law and independent standard output equals half the signal power. -/
theorem gaussian_fresh_output_joint_kl {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → V n}
    (hX : Measurable X) (hSq : Integrable (fun x => nsq (X x)) μ) :
    let J := (μ.prod (gam n 1)).map (fun p => (p.1, X p.1 + p.2))
    klDiv J (μ.prod (gam n 1)) ≠ ⊤ ∧
      (klDiv J (μ.prod (gam n 1))).toReal = (∫ x, nsq (X x) ∂μ) / 2 := by
  let ζ := μ.prod (gam n 1)
  let A (p : Ω × V n) := nsq (X p.1)
  let B (p : Ω × V n) := nsq p.2
  let C (p : Ω × V n) := dot (X p.1) p.2
  have iA : Integrable A ζ := hSq.comp_fst _
  have iB : Integrable B ζ := integrable_nsq_gam_one.comp_snd μ
  have hC : Measurable C := measurable_dot.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  have iC : Integrable C ζ := ((iA.add iB).div_const 2).mono'
    hC.aestronglyMeasurable (ae_of_all _ fun p => abs_dot_le (X p.1) p.2)
  have hY : (fun p : Ω × V n => nsq (X p.1 + p.2)) = (A + fun p => 2 * C p) + B :=
    funext fun p => nsq_add (X p.1) p.2
  have iY : Integrable (fun p : Ω × V n => nsq (X p.1 + p.2)) ζ := by
    rw [hY]
    exact (iA.add (iC.const_mul 2)).add iB
  have eC : ∫ p, C p ∂ζ = 0 := by
    rw [integral_prod _ iC]
    simp [C, integral_dot_const_gam_one]
  have eB : ∫ p, B p ∂ζ = (n : ℝ) := by
    rw [integral_prod _ iB]
    simp [B, integral_nsq_gam_one]
  have eA : ∫ p, A p ∂ζ = ∫ x, nsq (X x) ∂μ := by
    rw [integral_prod _ iA]
    simp [A]
  obtain ⟨hFin, hVal⟩ := gaussian_output_joint_divergence hX (v := 1) zero_lt_one iY
  refine ⟨hFin, ?_⟩
  rw [hVal, hY, integral_add' (iA.add (iC.const_mul 2)) iB, integral_add' iA (iC.const_mul 2),
    integral_const_mul, eA, eB, eC, Real.log_one]
  ring

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
