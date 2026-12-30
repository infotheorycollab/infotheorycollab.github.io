import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoTransfer
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Lean.Util.CollectAxioms

/-! # High-noise limit of the BSC triple-overlap exponent -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private theorem positive_dilation_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => a * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hId.const_mul a
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos ha hx

private theorem cosh_sub_one_ratio :
    Tendsto (fun x : ℝ => (Real.cosh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hSinh : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hHalf := hSinh.comp (positive_dilation_tendsto (a := 1 / 2) (by norm_num))
  have h := (hHalf.pow 2).div_const (2 : ℝ)
  simp only [one_pow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have hCosh := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at hCosh
  have hC : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by linarith only [hCosh]
  simp only [Function.comp_apply]
  rw [hC, show (1 / 2 : ℝ) * x = x / 2 by ring]
  field_simp [hx.ne']

/-- The exact quadratic leading coefficient of log cosh at zero. -/
theorem log_cosh_over_sq_tendsto :
    Tendsto (fun x : ℝ => Real.log (Real.cosh x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hLog : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.log_one, sub_zero, inv_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
  have hCosh₀ : Tendsto (fun x : ℝ => Real.cosh x - 1) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto Real.cosh (𝓝[>] (0 : ℝ)) (𝓝 (Real.cosh 0)) :=
      Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.cosh_zero, sub_self] using h.sub_const (1 : ℝ)
  have hCoshPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < Real.cosh x - 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    exact sub_pos.mpr (Real.one_lt_cosh.mpr hx.ne')
  have hCosh : Tendsto (fun x : ℝ => Real.cosh x - 1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hCosh₀, hCoshPos⟩
  have h := (hLog.comp hCosh).mul cosh_sub_one_ratio
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hCoshPos, self_mem_nhdsWithin] with x hCoshX hx
  change 0 < x at hx
  change (Real.log (1 + (Real.cosh x - 1)) / (Real.cosh x - 1)) * ((Real.cosh x - 1) / x ^ 2) = _
  rw [show 1 + (Real.cosh x - 1) = Real.cosh x by ring]
  field_simp [hCoshX.ne', hx.ne']

private theorem kappaBSC_v_tendsto_zero :
    Tendsto kappaBSC_v (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have hSmall : Tendsto (fun x : ℝ => Real.log (Real.cosh ((1 / 3) * x)) / ((1 / 3) * x) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
    log_cosh_over_sq_tendsto.comp (positive_dilation_tendsto (a := 1 / 3) (by norm_num))
  have hRaw := (hSmall.div log_cosh_over_sq_tendsto (by norm_num)).const_mul (1 / 9 : ℝ)
  rw [show (1 / 9 : ℝ) * ((1 / 2) / (1 / 2)) = 1 / 9 by norm_num] at hRaw
  have hRatio : Tendsto (fun x : ℝ => Real.log (Real.cosh (x / 3)) / Real.log (Real.cosh x))
      (𝓝[>] 0) (𝓝 (1 / 9)) := by
    refine hRaw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    change (1 / 9 : ℝ) * ((Real.log (Real.cosh ((1 / 3) * x)) / ((1 / 3) * x) ^ 2) /
      (Real.log (Real.cosh x) / x ^ 2)) = _
    rw [show (1 / 3 : ℝ) * x = x / 3 by ring]
    have hCosh := Real.one_lt_cosh.mpr hx.ne'
    field_simp [hx.ne', (Real.log_pos hCosh).ne'] <;> ring
  have h := (hRatio.const_mul (3 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  norm_num at h
  exact h

/-- As the Bhattacharyya coefficient increases to one, the BSC overlap
parameter converges to the exact high-noise limit 2/3. -/
theorem kappaBSC_tendsto_one :
    Tendsto kappaBSC (𝓝[<] 1) (𝓝 (2 / 3)) := by
  let inv (z : ℝ) := 1 / z
  have hInv : Tendsto inv (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt inv 1 := continuousAt_const.div continuousAt_id one_ne_zero
    simpa [inv] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hAbove : ∀ᶠ z : ℝ in 𝓝[<] 1, 1 < inv z := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    exact (one_lt_div hz.1).mpr hz.2
  have hInvWithin : Tendsto inv (𝓝[<] 1) (𝓝[Ici 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hInv, hAbove.mono fun _ h => h.le⟩
  have hC : Tendsto Real.arcosh (𝓝[Ici 1] (1 : ℝ)) (𝓝 0) := by
    simpa only [Real.arcosh_zero] using
      (Real.continuousOn_arcosh 1 (mem_Ici.mpr le_rfl)).tendsto
  have hV : Tendsto (fun z => arcosh (inv z)) (𝓝[<] 1) (𝓝[>] 0) := by
    change Tendsto (fun z => Real.arcosh (inv z)) (𝓝[<] 1) (𝓝[>] 0)
    exact tendsto_nhdsWithin_iff.mpr ⟨hC.comp hInvWithin, hAbove.mono fun _ h => Real.arcosh_pos h⟩
  exact kappaBSC_v_tendsto_zero.comp hV

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``log_cosh_over_sq_tendsto, ``kappaBSC_tendsto_one] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
