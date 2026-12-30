import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Projection
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def covMatrix (T : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => min (u i) (u j) - u i*u j/T)

theorem quad_eq (T : ℝ) (u t : ι → ℝ) :
    t ⬝ᵥ covMatrix T u *ᵥ t = bridgeVar T u t := by
  simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, bridgeVar, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cov_psd (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T))) :
    (covMatrix T u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [covMatrix,min_comm,mul_comm]
  · intro t
    rw [star_trivial,quad_eq]
    apply ge_of_tendsto (variance_limit A hT hw hu t)
    filter_upwards [A.nTop.eventually (eventually_gt_atTop 1)] with j hj
    exact variance_pos hj (A.bounds j).1 (A.bounds j).2 _

noncomputable def countVector (A : ArrayData ι) (j : ℕ) (σ : Shuffle (A.n j)) :
    EuclideanSpace ℝ ι := WithLp.toLp 2
      (fun i => deviation (A.x j ∘ σ) (A.k j) (A.w j) (A.s j i))

theorem projected_inner (A : ArrayData ι) (j : ℕ) (σ : Shuffle (A.n j))
    (t : EuclideanSpace ℝ ι) : ⟪countVector A j σ,t⟫ = projected A t j σ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

noncomputable def countLaw (A : ArrayData ι) (j : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨(Fintype.card (Shuffle (A.n j)) : ℝ≥0∞)⁻¹ •
    ∑ σ, Measure.dirac (countVector A j σ), by
      constructor
      simp [Measure.sum_apply,Measure.finsetSum_apply,ENNReal.inv_mul_cancel,
        Fintype.card_ne_zero]⟩

theorem count_transform (A : ArrayData ι) (j : ℕ) (t : EuclideanSpace ℝ ι) :
    charFun (countLaw A j) t =
      (mean (fun σ => cos (projected A t j σ)) : ℂ) +
      (mean (fun σ => sin (projected A t j σ)) : ℂ) * Complex.I := by
  rw [charFun_apply]
  simp only [countLaw,ProbabilityMeasure.coe_mk,integral_smul_measure]
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac,projected_inner,Complex.exp_ofReal_mul_I, Finset.sum_add_distrib,
    ← Finset.sum_mul,ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, mean,
    Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  ring

/-- Weak convergence to the centered Gaussian bridge with the actual grid
covariance, including degenerate coordinates at endpoints. -/
theorem weak_bridge (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T))) :
    Tendsto (countLaw A) atTop
      (𝓝 (⟨multivariateGaussian 0 (covMatrix T u), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  obtain ⟨hc,hs⟩ := projected_limit A hT hw hu t
  simp only [count_transform,ProbabilityMeasure.coe_mk,
    charFun_multivariateGaussian (cov_psd A hT hw hu),inner_zero_right,quad_eq]
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).mul_const Complex.I)
  simpa [Function.comp_def, Complex.ofReal_exp, neg_div] using hh

run_cmd do
  for result in #[``quad_eq, ``cov_psd, ``projected_inner, ``count_transform, ``weak_bridge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
