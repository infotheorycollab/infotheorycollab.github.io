import Mathlib.Probability.Distributions.Gaussian.CharFun
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]


variable [MeasurableSpace E] [BorelSpace E] {Q P : Measure E}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
open ProbabilityTheory

theorem gaussian_of_gaussian_sum [IsGaussian P] [IsGaussian (Q ∗ P)] : IsGaussian Q := by
  obtain ⟨m₁,F₁,h₁,he₁⟩ := isGaussian_iff_gaussian_charFun.mp
    (inferInstance : IsGaussian (Q ∗ P))
  obtain ⟨m₂,F₂,h₂,he₂⟩ := isGaussian_iff_gaussian_charFun.mp
    (inferInstance : IsGaussian P)
  let m := m₁-m₂
  let F := F₁-F₂
  have he (v : E) : charFun Q v = Complex.exp ((⟪v,m⟫ : ℂ)*Complex.I - (F v v : ℂ)/2) := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((⟪v,m₂⟫ : ℂ)*Complex.I - (F₂ v v : ℂ)/2))
    calc
      _ = charFun (Q ∗ P) v := by rw [← he₂ v,charFun_conv]
      _ = _ := by
        rw [he₁ v,← Complex.exp_add]
        congr 1
        simp only [m,F,inner_sub_right,ContinuousLinearMap.sub_apply,Complex.ofReal_sub]
        ring
  refine isGaussian_iff_gaussian_charFun.mpr ⟨m,F,⟨⟨fun x y => ?_⟩,⟨fun v => ?_⟩⟩,he⟩
  · change F₁ x y-F₂ x y = F₁ y x-F₂ y x
    rw [show F₁ x y = F₁ y x from h₁.eq x y,show F₂ x y = F₂ y x from h₂.eq x y]
  have hnorm := norm_charFun_le_one (μ := Q) v
  rw [he,Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp] at hnorm
  have hre : ((⟪v,m⟫ : ℂ)*Complex.I-(F v v : ℂ)/2).re = -F v v/2 := by
    norm_num [Complex.sub_re,Complex.mul_re,Complex.div_re] <;> ring
  rw [hre] at hnorm
  change 0 ≤ F v v
  linarith

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.gaussian_of_gaussian_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
