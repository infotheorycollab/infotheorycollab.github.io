import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeGrid
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}

abbrev Sample (b : ℕ) := EuclideanSpace ℝ (Fin b)
abbrev Twins (b : ℕ) := Sample b × Sample b
noncomputable abbrev twins (T : ℝ) (u : Fin b → ℝ) := (bridge T u).prod (bridge T u)

noncomputable def delta (i : Fin b) : Twins b →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _) -
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

theorem delta_apply (i : Fin b) (p : Twins b) : delta i p = p.1 i - p.2 i := rfl

theorem gaussian_linear_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (L : Twins b →L[ℝ] F) :
    HasGaussianLaw L (twins T u) :=
  IsGaussian.hasGaussianLaw_id.map L

theorem delta_mean (i : Fin b) : (∫ p, delta i p ∂twins T u) = 0 := by
  have h := (IsGaussian.hasGaussianLaw_id (μ := bridge T u)).map
    (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hi : Integrable (fun x => x i) (bridge T u) := h.integrable
  change (∫ p, p.1 i - p.2 i ∂twins T u) = 0
  rw [integral_sub (hi.comp_fst _) (hi.comp_snd _),integral_fun_fst (fun x : Sample b => x i),
    integral_fun_snd (fun x : Sample b => x i),sub_self]

theorem delta_cov (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) (i j : Fin b) :
    cov[delta i,delta j; twins T u] = 2*(min (u i) (u j) - u i*u j/T) := by
  let μ := bridge T u
  let f := fun i (x : Sample b) => x i
  have hm (i) : Measurable (f i) := by unfold f; fun_prop
  have hl (i) : MemLp (f i) 2 μ :=
    (IsGaussian.hasGaussianLaw_id.map (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  have h1 (i) : MemLp (fun p : Twins b => p.1 i) 2 (μ.prod μ) := (hl i).comp_fst μ
  have h2 (i) : MemLp (fun p : Twins b => p.2 i) 2 (μ.prod μ) := (hl i).comp_snd μ
  have hx (i j) : cov[fun p : Twins b => p.1 i,fun p => p.2 j; μ.prod μ] = 0 :=
    (indepFun_prod (hm i) (hm j)).covariance_eq_zero (h1 i) (h2 j)
  have hy (i j) : cov[fun p : Twins b => p.2 i,fun p => p.1 j; μ.prod μ] = 0 :=
    (indepFun_prod (hm j) (hm i)).symm.covariance_eq_zero (h2 i) (h1 j)
  have he {r : Twins b → Sample b} (hr : MeasurePreserving r (μ.prod μ) μ) :
      cov[fun p => r p i,fun p => r p j; μ.prod μ] = covMatrix T u i j := by
    rw [← covariance_map_fun (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
      hr.measurable.aemeasurable,hr.map_eq]
    exact covariance_eval_multivariateGaussian (grid_psd hT hu) i j
  change cov[fun p : Twins b => p.1 i-p.2 i,fun p => p.1 j-p.2 j; μ.prod μ] = _
  rw [covariance_fun_sub_fun_sub (h1 i) (h2 i) (h1 j) (h2 j),hx,hy,
    he measurePreserving_fst,he measurePreserving_snd]
  simp [covMatrix,two_mul]

run_cmd do
  for result in #[``delta_apply, ``gaussian_linear_map, ``delta_mean, ``delta_cov] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
