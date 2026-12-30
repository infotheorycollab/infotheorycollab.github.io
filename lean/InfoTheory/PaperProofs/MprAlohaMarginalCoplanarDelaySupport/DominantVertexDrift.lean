import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import Lean.Util.CollectAxioms

/-! The quadratic drift ingredients at the scaled scheduler vertices. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- A unit service increment and a nonnegative arrival with finite second
moment give the quadratic drift inequality for a busy queue. -/
theorem mpr_coordinate_square_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : ℝ) (hq : 0 ≤ q)
    (A D : Ω → ℝ) (hA : Measurable A) (hD : Measurable D)
    (hA0 : ∀ z, 0 ≤ A z) (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∀ z, D z ≤ 1)
    (hAI : Integrable A μ) (hDI : Integrable D μ)
    (hA2 : Integrable (fun z => A z ^ 2) μ) :
    (∫ z, (q + A z - D z) ^ 2 - q ^ 2 ∂μ) ≤
      2 * q * ((∫ z, A z ∂μ) - (∫ z, D z ∂μ)) + (∫ z, A z ^ 2 ∂μ) + 1 := by
  let f := fun z => (q + A z - D z) ^ 2 - q ^ 2
  let g := fun z => 2 * q * (A z - D z) + A z ^ 2 + 1
  have hfg (z : Ω) : f z ≤ g z := by
    have hd2 : D z ^ 2 ≤ 1 := by
      simpa [pow_two] using mul_le_mul (hD1 z) (hD1 z) (hD0 z) (zero_le_one : (0 : ℝ) ≤ 1)
    have hAD : 0 ≤ A z * D z := mul_nonneg (hA0 z) (hD0 z)
    dsimp [f, g]
    nlinarith only [hd2, hAD]
  have hfm : Measurable f := by unfold f; fun_prop
  have hfInt : Integrable f μ := by
    apply ((integrable_const (q ^ 2)).add
      (((hAI.const_mul (2 * q)).add hA2).add (integrable_const (1 : ℝ)))).mono'
      hfm.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · dsimp [f]
      linarith [sq_nonneg (q + A z - D z), sq_nonneg (A z),
        mul_nonneg (show 0 ≤ 2 * q by positivity) (hA0 z)]
    · change f z ≤ q ^ 2 + (2 * q * A z + A z ^ 2 + 1)
      calc
        f z ≤ g z := hfg z
        _ ≤ _ := by
          have hprod := mul_nonneg (show 0 ≤ 2 * q by positivity) (hD0 z)
          dsimp only [g]
          nlinarith only [hprod, sq_nonneg q]
  have hgInt : Integrable g μ :=
    (((hAI.sub hDI).const_mul (2 * q)).add hA2).add (integrable_const 1)
  calc
    (∫ z, f z ∂μ) ≤ ∫ z, g z ∂μ := integral_mono hfInt hgInt hfg
    _ = _ := by
      let g₁ : Ω → ℝ := fun z => 2 * q * (A - D) z
      let g₂ : Ω → ℝ := fun z => A z ^ 2
      let g₃ : Ω → ℝ := fun _ => 1
      have hg₁ : Integrable g₁ μ := (hAI.sub hDI).const_mul (2 * q)
      have hg₂ : Integrable g₂ μ := hA2
      have hg₃ : Integrable g₃ μ := integrable_const 1
      calc
        (∫ z, g z ∂μ) = (∫ z, (g₁ + g₂) z ∂μ) + ∫ z, g₃ z ∂μ :=
          integral_add (hg₁.add hg₂) hg₃
        _ = (∫ z, g₁ z ∂μ) + (∫ z, g₂ z ∂μ) + ∫ z, g₃ z ∂μ :=
          congrArg (fun v : ℝ => v + ∫ z, g₃ z ∂μ) (integral_add hg₁ hg₂)
        _ = _ := by
          have h₁ : (∫ z, g₁ z ∂μ) = 2 * q * (∫ z, (A - D) z ∂μ) :=
            integral_const_mul (2 * q) (A - D)
          have hsub : (∫ z, (A - D) z ∂μ) = (∫ z, A z ∂μ) - ∫ z, D z ∂μ :=
            integral_sub hAI hDI
          have h₃ : (∫ z, g₃ z ∂μ) = 1 := by simp [g₃]
          rw [h₁, hsub, h₃] <;> rfl

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``mpr_coordinate_square_drift).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "mpr_coordinate_square_drift depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
