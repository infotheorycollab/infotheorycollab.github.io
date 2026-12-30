import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Orthogonal invariance determines a probability measure on a fixed sphere. -/

noncomputable section

open MeasureTheory Complex
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private lemma invariant_charFun_eq {μ : Measure E}
    (hμ : ∀ R : E ≃ₗᵢ[ℝ] E, μ.map R = μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    charFun μ x = charFun μ y := by
  let R := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub hxy
  calc
    charFun μ x = charFun (μ.map R) (R x) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [R.inner_map_map]
    _ = _ := by rw [hμ R, hR]

/-- The Fourier transforms of two invariant sphere laws are radial. Averaging both
over unit test directions at a fixed radius and exchanging the integrals identifies them. -/
theorem orthogonal_invariant_sphere_unique {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ R : E ≃ₗᵢ[ℝ] E, μ.map R = μ)
    (hν : ∀ R : E ≃ₗᵢ[ℝ] E, ν.map R = ν)
    (hμunit : ∀ᵐ x ∂μ, ‖x‖ = 1) (hνunit : ∀ᵐ x ∂ν, ‖x‖ = 1) : μ = ν := by
  apply Measure.ext_of_charFun
  funext v
  let r := ‖v‖
  let K : E → E → ℂ := fun x y => Complex.exp (↑⟪x, r • y⟫ * I)
  have hK : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by unfold K Function.uncurry; fun_prop) ?_
    exact Filter.Eventually.of_forall fun z => by
      change ‖Complex.exp (↑⟪z.1, r • z.2⟫ * I)‖ ≤ 1
      rw [Complex.norm_exp_ofReal_mul_I]
  have hnorm {x : E} (hx : ‖x‖ = 1) : ‖r • x‖ = ‖v‖ := by
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
  have hKsym (x y : E) : K x y = K y x := by
    unfold K
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x y]
  calc
    charFun μ v = ∫ y, ∫ x, K x y ∂μ ∂ν := by
      have heq : (fun y => ∫ x, K x y ∂μ) =ᵐ[ν] fun _ => charFun μ v :=
        hνunit.mono fun _ hy => invariant_charFun_eq hμ (hnorm hy)
      rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]
    _ = ∫ x, ∫ y, K x y ∂ν ∂μ := (integral_integral_swap hK).symm
    _ = charFun ν v := by
      have heq : (fun x => ∫ y, K x y ∂ν) =ᵐ[μ] fun _ => charFun ν v := by
        filter_upwards [hμunit] with x hx
        simp_rw [hKsym x]
        exact invariant_charFun_eq hν (hnorm hx)
      rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]

run_cmd do
  let result := ``orthogonal_invariant_sphere_unique
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
