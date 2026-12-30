import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PointBridge

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lemma 1, first assertion. Joint weak convergence, first absolute moments
of the Euclidean norm and each coordinate. The location law can be any law
on the product of half-open unit intervals, independent of the masks.
The averaged coupling is `point_coupling`. -/
theorem lemma_bridge (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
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
    Tendsto (fun j => ∫ x, ‖x‖ ∂(P j : Measure (EuclideanSpace ℝ ι))) atTop
      (𝓝 (∫ x, ‖x‖ ∂multivariateGaussian 0 (covMatrix T u))) ∧
    ∀ i : ι, Tendsto (fun j => ∫ x : EuclideanSpace ℝ ι, |x i| ∂(P j : Measure (EuclideanSpace ℝ ι))) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ ι, |x i| ∂multivariateGaussian 0 (covMatrix T u))) := by
  obtain ⟨ht,hm⟩ := conditional_point_limit p hT u hu hk h1 h2 L
  refine ⟨ht,hm _ 1 lipschitzWith_one_norm norm_nonneg (fun _ => le_rfl),?_⟩
  intro i
  refine hm (fun x => |x i|) 1 ?_ (fun x => abs_nonneg _) (fun x => by simpa using PiLp.norm_apply_le x i)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (lipschitzWith_one_norm.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y i) (by positivity))

run_cmd do
  for result in #[``lemma_bridge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
