import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PointLift

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped NNReal

theorem norm_max {x y : EuclideanSpace ℝ ι} {δ : ℝ} (hd : 0 ≤ δ) (h : maxError (x,y) ≤ δ) :
    dist x y ≤ √(Fintype.card ι : ℝ)*δ := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans (b := ∑ _i : ι, δ^2) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  have hi : ‖(x-y) i‖ ≤ δ := (pi_norm_le_iff_of_nonneg hd).mp h i
  rw [Real.norm_eq_abs] at hi
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

theorem test_error {Ω : Type} [MeasurableSpace Ω] {X Y : Ω → EuclideanSpace ℝ ι}
    (P : Measure Ω) [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ z, maxError (Y z,X z) ≤ δ)
    {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hi : Integrable f (P.map X)) :
    |(∫ x, f x ∂P.map Y) - (∫ x, f x ∂P.map X)| ≤ L * (√(Fintype.card ι : ℝ)*δ) := by
  have hx : Integrable (fun z => f (X z)) P :=
    (integrable_map_measure hf.continuous.aestronglyMeasurable hX.aemeasurable).mp hi
  have he (z : Ω) : ‖f (Y z)-f (X z)‖ ≤ L * (√(Fintype.card ι : ℝ)*δ) := by
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (norm_max hd (h z)) (by positivity))
  have hu : Integrable (fun z => f (Y z)-f (X z)) P := by
    apply (integrable_const _).mono'
      ((hf.continuous.measurable.comp hY).sub (hf.continuous.measurable.comp hX)).aestronglyMeasurable
    exact Filter.Eventually.of_forall he
  have hy : Integrable (fun z => f (Y z)) P := by
    apply (hu.add hx).congr
    filter_upwards with z
    exact sub_add_cancel _ _
  rw [integral_map hY.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map hX.aemeasurable hf.continuous.aestronglyMeasurable,← integral_sub hy hx,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hu.norm (integrable_const _) he).trans_eq (by simp))

noncomputable def pointLaw (n k : ℕ) (L : Measure (Points n)) [IsProbabilityMeasure L]
    (T w : ℝ) (u : ι → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨(sampleLaw n k L).map (fun z => pointVector z T w u),
    ⟨by rw [Measure.map_apply (point_measurable T w u) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩

run_cmd do
  for result in #[``norm_max, ``test_error] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
