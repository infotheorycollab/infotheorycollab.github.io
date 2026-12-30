import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TaylorEight
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.NormalMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
open Real
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def exponent (x y : ℝ) := 3*√(x*(1-x))*normalized y
noncomputable def integrand (x y : ℝ) := 1-exp (-exponent x y)
noncomputable def psi (x : ℝ) := ∫ y, integrand x y ∂gaussianReal 0 1

theorem integrand_bound (x y : ℝ) : ‖integrand x y‖ ≤ 1 := by
  have h : 0 ≤ exponent x y := by unfold exponent normalized; positivity
  rw [Real.norm_eq_abs,integrand,abs_le]
  exact ⟨by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h)],by linarith [exp_pos (-exponent x y)]⟩

theorem integrand_int (x : ℝ) : Integrable (integrand x) (gaussianReal 0 1) := by
  apply (integrable_const (1:ℝ)).mono' _ (ae_of_all _ (integrand_bound x))
  apply Measurable.aestronglyMeasurable
  unfold integrand exponent normalized
  fun_prop

theorem psi_continuous : Continuous psi := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt psi
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => (integrand_int t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (integrand_bound t)) (integrable_const _)
  filter_upwards with y
  exact (show Continuous (fun t => integrand t y) by unfold integrand exponent; fun_prop).continuousAt

noncomputable def factor (k : ℕ) :=
  coeff k * 3^(k+1) * (Gamma ((((k+1:ℕ):ℝ)+1)/2) / √π)
noncomputable def polyMean (x : ℝ) := ∑ k ∈ Finset.range 8, factor k * √(x*(1-x))^(k+1)
noncomputable def term (k : ℕ) := factor k *
  (Gamma (1+((k+1:ℕ):ℝ)/2)^2 / Gamma (2+((k+1:ℕ):ℝ)))

theorem poly_le (x : ℝ) : polyMean x ≤ psi x := by
  let f (k : ℕ) (y : ℝ) :=
    (coeff k * 3^(k+1) * √(x*(1-x))^(k+1)) * normalized y ^ (k+1)
  have hi (k : ℕ) : Integrable (f k) (gaussianReal 0 1) := (normal_integrable _).const_mul _
  have he (y : ℝ) : ∑ k ∈ Finset.range 8, f k y = poly (exponent x y) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [f,exponent,mul_pow]
    ring
  have h := integral_mono (integrable_finsetSum (Finset.range 8) (fun k _ => hi k))
    (integrand_int x) (fun y => by rw [he]; exact taylor8 (by unfold exponent normalized; positivity))
  rw [integral_finsetSum _ (fun k _ => hi k)] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro k _
  unfold factor f
  rw [integral_const_mul,normal_moment]
  exact le_of_eq (by ring)

theorem psi_integral : ∑ k ∈ Finset.range 8, term k ≤ ∫ x in Set.Ioc 0 1, psi x := by
  have hi (k : ℕ) : IntegrableOn (fun x => factor k * √(x*(1-x))^(k+1)) (Set.Ioc 0 1) :=
    (show Continuous (fun x => factor k * √(x*(1-x))^(k+1)) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have h := integral_mono (integrable_finsetSum (Finset.range 8) (fun k _ => hi k))
    (psi_continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) poly_le
  rw [integral_finsetSum _ (fun k _ => hi k)] at h
  simpa only [integral_const_mul,beta_standard,term] using h

run_cmd do
  for result in #[``integrand_bound, ``integrand_int, ``psi_continuous, ``poly_le, ``psi_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
