import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PointLimit

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped NNReal
theorem conditional_point_limit (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j)
    (h1 : Tendsto (fun j => (k j:ℝ) / ((sites p T j:ℝ)*p.q j)) atTop (𝓝 1))
    (h2 : Tendsto (fun j => ((sites p T j:ℝ)-k j) /
      ((sites p T j:ℝ)*(1-p.q j))) atTop (𝓝 1))
    (L : ∀ j, Measure (Points (sites p T j))) [∀ j, IsProbabilityMeasure (L j)] :
    let P := fun j => pointLaw (sites p T j) (k j) (L j) T (w p j) u
    Tendsto P atTop
      (𝓝 (⟨multivariateGaussian 0 (covMatrix T u), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) ∧
    ∀ (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ≥0), LipschitzWith c f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ ‖x‖) →
      Tendsto (fun j => ∫ x, f x ∂(P j : Measure (EuclideanSpace ℝ ι))) atTop
        (𝓝 (∫ x, f x ∂multivariateGaussian 0 (covMatrix T u))) := by
  let P := fun j => pointLaw (sites p T j) (k j) (L j) T (w p j) u
  let A := experiment p hT u hk
  obtain ⟨hw,hm⟩ := rounded_bridge p hT u hu hk h1 h2
  have transfer (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ≥0) (hf : LipschitzWith c f)
      {l : ℝ} (ht : Tendsto (fun j => ∫ x, f x ∂(countLaw A j)) atTop (𝓝 l)) :
      Tendsto (fun j => ∫ x, f x ∂(P j)) atTop (𝓝 l) := by
    have h0 : Tendsto (fun j => (c:ℝ)*(√(Fintype.card ι:ℝ)*(1/w p j))) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (physical_scales p).1).const_mul (√(Fintype.card ι:ℝ))).const_mul (c:ℝ)
    have he : ∀ᶠ j in atTop, |(∫ x, f x ∂(P j)) - ∫ x, f x ∂(countLaw A j)| ≤
        (c:ℝ)*(√(Fintype.card ι:ℝ)*(1/w p j)) := by
      filter_upwards [(physical_scales p).1.eventually (eventually_gt_atTop 0),
        (sites_top p hT).eventually (eventually_gt_atTop 0)] with j hw' hn
      have hX : Measurable (fun z : Sample (sites p T j) => roundedVector z.1 T (w p j) u) :=
        (measurable_of_finite (fun m : Word (sites p T j) => roundedVector m T (w p j) u)).comp
          measurable_fst
      have hs := (sample_rounded p hT u j (k j) (hk j) (L j)).trans (slice_eq p hT u hk j)
      have hi := count_integrable A j f
      have hx := test_error (sampleLaw (sites p T j) (k j) (L j)) hX (point_measurable T (w p j) u)
        (show 0 ≤ 1/w p j by positivity) (fun z => point_bound z hn hT hw' hu) hf
        (by rw [hs]; exact hi)
      rw [hs] at hx
      exact hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he,h0.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with j hj hb hl
    rw [Real.dist_eq] at hl ⊢
    exact lt_of_le_of_lt (abs_sub_le _ _ _) (by linarith)
  constructor
  · apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f hb ⟨c,hc⟩
    exact transfer f c hc (tendsto_iff_forall_lipschitz_integral_tendsto.mp hw f hb ⟨c,hc⟩)
  · intro f c hf hf0 hf1
    apply transfer f c hf
    simp_rw [count_integral]
    exact hm f hf.continuous hf0 hf1

run_cmd do
  for result in #[``conditional_point_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
