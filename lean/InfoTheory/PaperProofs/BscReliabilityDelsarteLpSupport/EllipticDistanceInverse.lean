import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EllipticRemainder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quantitative approach to the high-noise elliptic endpoint -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open intervalIntegral

/-- The Legendre integrals give the global lower bound κ/4 on the offset
from one half, sufficient to control the inverse branch at its endpoint. -/
theorem ellipticEta_ge_quarter (H : EllipticExpansionDLMF) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hK : H.K κ = ∫ t : ℝ in 0..(Real.pi / 2),
      (Real.sqrt (1 - κ ^ 2 * Real.sin t ^ 2))⁻¹)
    (hE : H.E κ = ∫ t : ℝ in 0..(Real.pi / 2),
      Real.sqrt (1 - κ ^ 2 * Real.sin t ^ 2)) :
    κ / 4 ≤ ellipticEta H κ := by
  let g (t : ℝ) := Real.sqrt (1 - κ ^ 2 * Real.sin t ^ 2)
  have hgCont : Continuous g := by unfold g; fun_prop
  have hkSquare : κ ^ 2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hκ₁) (by positivity : 0 < 1 + κ)]
  have hRad (t : ℝ) : 0 < 1 - κ ^ 2 * Real.sin t ^ 2 := by
    have hSin : Real.sin t ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
    nlinarith only [hkSquare, mul_le_mul_of_nonneg_left hSin (sq_nonneg κ)]
  have hgPos (t : ℝ) : 0 < g t := Real.sqrt_pos.mpr (hRad t)
  have hgLe (t : ℝ) : g t ≤ 1 := by
    calc
      g t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (by positivity))
      _ = 1 := Real.sqrt_one
  have hInvCont : Continuous (fun t => (g t)⁻¹) :=
    continuous_iff_continuousAt.mpr fun t => (hgCont.continuousAt).inv₀ (hgPos t).ne'
  have hCosCont : Continuous (fun t : ℝ => Real.cos t ^ 2) := Real.continuous_cos.pow 2
  have hRatioCont : Continuous (fun t => Real.cos t ^ 2 * (g t)⁻¹) := hCosCont.mul hInvCont
  have hIdentity (t : ℝ) : g t - (1 - κ ^ 2) * (g t)⁻¹ =
      κ ^ 2 * (Real.cos t ^ 2 * (g t)⁻¹) := by
    have hSq : (g t) ^ 2 = 1 - κ ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt (hRad t).le
    have hTrig := congrArg (fun a : ℝ => κ ^ 2 * a) (Real.sin_sq_add_cos_sq t)
    field_simp [(hgPos t).ne']
    nlinarith only [hSq, hTrig]
  have hInt : H.E κ - (1 - κ ^ 2) * H.K κ =
      κ ^ 2 * ∫ t : ℝ in 0..(Real.pi / 2), Real.cos t ^ 2 * (g t)⁻¹ := by
    rw [hK, hE]
    change (∫ t in 0..(Real.pi / 2), g t) - (1 - κ ^ 2) *
        (∫ t in 0..(Real.pi / 2), (g t)⁻¹) = _
    have hWeighted : IntervalIntegrable (fun t : ℝ => (1 - κ ^ 2) * (g t)⁻¹)
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (continuous_const.mul hInvCont).intervalIntegrable _ _
    rw [← integral_const_mul, ← integral_sub (hgCont.intervalIntegrable _ _) hWeighted, ← integral_const_mul]
    exact integral_congr (fun t _ => hIdentity t)
  have hCompare : (∫ t : ℝ in 0..(Real.pi / 2), Real.cos t ^ 2) ≤
      ∫ t : ℝ in 0..(Real.pi / 2), Real.cos t ^ 2 * (g t)⁻¹ := by
    apply integral_mono_on (by positivity) (hCosCont.intervalIntegrable _ _) (hRatioCont.intervalIntegrable _ _)
    intro t _
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_inv₀ (hgPos t)).mpr (hgLe t))
  rw [integral_cos_sq, Real.cos_pi_div_two, Real.sin_zero, mul_zero, zero_mul, zero_sub] at hCompare
  have hCompare' : Real.pi / 4 ≤ ∫ t : ℝ in 0..(Real.pi / 2), Real.cos t ^ 2 * (g t)⁻¹ := by
    linarith only [hCompare]
  unfold ellipticEta
  rw [hInt]
  apply (le_div_iff₀ (mul_pos Real.pi_pos hκ₀)).mpr
  calc
    κ / 4 * (Real.pi * κ) = κ ^ 2 * (Real.pi / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCompare' (sq_nonneg _)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``ellipticEta_ge_quarter).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ellipticEta_ge_quarter depends on disallowed axioms: {extra}"
