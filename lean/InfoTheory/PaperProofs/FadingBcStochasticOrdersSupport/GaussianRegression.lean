import Mathlib.Tactic.Linarith
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.LinearAlgebra.Dual.Lemmas

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Normal equations on a possibly singular finite-dimensional family. -/
theorem covariance_normal_equations {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (A : W →ₗ[ℝ] V) (x : V) :
    ∃ w, ∀ u, B (A u) (x - A w) = 0 := by
  let T := B.compl₁₂ A A
  let f := (B x).comp A
  have hf : f ∈ LinearMap.range T.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro u hu
    have hz : B (A u) (A u) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) u
    change B x (A u) = 0
    by_contra hn
    let t := -(B x x + 1) / (2 * B x (A u))
    have he : t * (2 * B x (A u)) = -(B x x + 1) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    have h := hp (x + t • A u)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hz, hs (A u) x] at h
    linarith
  obtain ⟨φ,hφ⟩ := hf
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℝ W).surjective φ
  refine ⟨w, fun u => ?_⟩
  have h : B (A u) (A w) = B x (A u) := LinearMap.congr_fun hφ u
  rw [map_sub, h, hs, sub_self]

/-- An arbitrary finite-dimensional Gaussian auxiliary admits an independent
Gaussian innovation. No invertibility or centering is required. -/
theorem gaussian_linear_innovation {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} {U : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (h : HasGaussianLaw (fun ω => (U ω, X ω)) P) :
    ∃ L : (ι → ℝ) →L[ℝ] (κ → ℝ),
      HasGaussianLaw (fun ω => X ω - L (U ω)) P ∧
      IndepFun U (fun ω => X ω - L (U ω)) P := by
  let Z := fun ω => (U ω, X ω)
  let F := ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)
  let G := ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)
  let A := ((ContinuousLinearMap.compL ℝ ((ι → ℝ) × (κ → ℝ)) (ι → ℝ) ℝ).flip F).toLinearMap
  let B := covarianceBilinDual (P.map Z)
  have eqs (j : κ) := covariance_normal_equations B.toBilinForm
    (fun x y => covarianceBilinDual_comm x y) (fun x => covarianceBilinDual_self_nonneg x)
    A ((ContinuousLinearMap.proj j).comp G)
  choose l hl using eqs
  let L := ContinuousLinearMap.pi l
  let R := G - L.comp F
  refine ⟨L, h.map_fun R, ?_⟩
  apply HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun i ω => U ω i) (Y := fun j ω => (X ω - L (U ω)) j)
  · exact h.map_fun (F.prod R)
  intro i j
  have e : covarianceBilinDual (P.map Z) ((ContinuousLinearMap.proj i).comp F)
      ((ContinuousLinearMap.proj j).comp G - (l j).comp F) = 0 :=
    hl j (ContinuousLinearMap.proj i)
  haveI := h.isProbabilityMeasure
  haveI : IsGaussian (P.map Z) := h.isGaussian_map
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covariance_map (by fun_prop) (by fun_prop) h.aemeasurable] at e
  exact e

open Lean in
run_cmd do
  for decl in [``covariance_normal_equations, ``gaussian_linear_innovation] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
