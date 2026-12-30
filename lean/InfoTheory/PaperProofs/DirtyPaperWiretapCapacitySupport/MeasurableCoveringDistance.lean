import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCoveringMeasure

/-! Joint measurability of the covering discrepancies over the random book. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]

/-- Pointwise form of the half-TV identity for a fixed bin. -/
theorem coveredOutput_distance {m : ℕ} (ν : Measure Y) [IsProbabilityMeasure ν]
    (L : Y × U → ℝ) (hi : ∀ x, Integrable (fun y => L (y,x)) ν)
    (hn : ∀ y x, 0 ≤ L (y,x)) (w : Fin m → U) :
    tvDist (coveredOutput ν L w) ν =
      ∫ y, |sampleMean (fun x => L (y,x)) w - 1| ∂ν := by
  let f := fun y => sampleMean (fun x => L (y,x)) w
  have hf : Integrable f ν := (integrable_finsetSum _ fun i _ => hi (w i)).const_mul _
  have hfn (y : Y) : 0 ≤ f y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hn y (w i))
  have hF : Integrable (fun y => ENNReal.ofReal (f y)) ν := by
    refine ⟨(ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ENNReal.ofReal (f y) ∂ν) < ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hfn)]
    exact ENNReal.ofReal_lt_top
  rw [coveredOutput, tvDist_withDensity_self_eq_integral hF]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change |1 - (ENNReal.ofReal (f y)).toReal| = |f y - 1|
    rw [ENNReal.toReal_ofReal (hfn y), abs_sub_comm]

theorem coveredOutput_distance_measurable {m : ℕ} (ν : Measure Y) [IsProbabilityMeasure ν]
    (L : Y × U → ℝ) (hL : Measurable L)
    (hi : ∀ x, Integrable (fun y => L (y,x)) ν) (hn : ∀ y x, 0 ≤ L (y,x)) :
    Measurable (fun w : Fin m → U => tvDist (coveredOutput ν L w) ν) := by
  simp_rw [coveredOutput_distance ν L hi hn]
  let f := fun z : (Fin m → U) × Y => sampleMean (fun x => L (z.2,x)) z.1
  have h : Measurable f := by
    unfold f sampleMean
    refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
    exact hL.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hAbs : Measurable (fun z => |f z - 1|) :=
    continuous_abs.measurable.comp (h.sub measurable_const)
  exact hAbs.stronglyMeasurable.integral_prod_right'.measurable

theorem coveredOutput_distance_integrable {m : ℕ} (hm : 0 < m)
    (μ : Measure (Fin m → U)) [IsFiniteMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (L : Y × U → ℝ) (hL : Measurable L) (hi : ∀ x, Integrable (fun y => L (y,x)) ν)
    (hn : ∀ y x, 0 ≤ L (y,x)) (h₁ : ∀ x, (∫ y, L (y,x) ∂ν) = 1) :
    Integrable (fun w : Fin m → U => tvDist (coveredOutput ν L w) ν / 2) μ := by
  refine (integrable_const (1:ℝ)).mono'
    ((coveredOutput_distance_measurable ν L hL hi hn).div_const 2).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  have : IsProbabilityMeasure (coveredOutput ν L w) := coveredOutput_probability ν hm L hi hn h₁ w
  have h := tvDist_le_add (μ := coveredOutput ν L w) (ν := ν)
  rw [Real.norm_of_nonneg (div_nonneg tvDist_nonneg (by norm_num))]
  simpa [probReal_univ] using (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))

open Lean in
run_cmd do
  for decl in #[``coveredOutput_distance, ``coveredOutput_distance_measurable,
      ``coveredOutput_distance_integrable] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
