import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Möbius coordinates for a conformal chart normalized to send a
specified interior point to zero. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def barrierDiskShift (a z : ℂ) : ℂ := (z-a)/(1-(starRingEnd ℂ a)*z)

private theorem disk_shift_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1-(starRingEnd ℂ a)*z ≠ 0 := by
  have hmul : ‖(starRingEnd ℂ a)*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have h := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
    simpa only [mul_one] using h.trans_lt (by simpa only [mul_one] using ha)
  intro h
  have h1 : (starRingEnd ℂ a)*z = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hmul
  exact lt_irrefl _ hmul

private theorem disk_shift_normSq_difference (a z : ℂ) :
    (1-(starRingEnd ℂ a)*z).normSq-(z-a).normSq =
      (1-a.normSq)*(1-z.normSq) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The standard shift sends the open unit disk into itself and its chosen
point to zero. -/
theorem barrier_disk_shift_mapsTo {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (barrierDiskShift a) (ball 0 1) (ball 0 1) ∧ barrierDiskShift a a = 0 := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine ⟨?_,by simp [barrierDiskShift]⟩
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have he := disk_shift_normSq_difference a z
  have ha0 : ‖a‖^2 < 1 := by nlinarith only [ha',norm_nonneg a, mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha'.le)]
  have hz0 : ‖z‖^2 < 1 := by nlinarith only [hz',norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz'.le)]
  have hp : 0 < (1-a.normSq)*(1-z.normSq) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact mul_pos (sub_pos.mpr ha0) (sub_pos.mpr hz0)
  have hlt : (z-a).normSq < (1-(starRingEnd ℂ a)*z).normSq := by linarith only [he,hp]
  have hdn := Complex.normSq_pos.mpr (disk_shift_den_ne ha' hz')
  have h : (barrierDiskShift a z).normSq < 1 := by
    rw [barrierDiskShift, Complex.normSq_div]
    exact (div_lt_one hdn).2 hlt
  rw [Complex.normSq_eq_norm_sq] at h
  apply mem_ball_zero_iff.mpr
  by_contra! h'
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h' 2
  nlinarith only [h,hsq]

/-- The normalizing shift is holomorphic on the open unit disk. -/
theorem barrier_disk_shift_differentiable {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (barrierDiskShift a) (ball 0 1) := by
  have hnum : DifferentiableOn ℂ (fun z : ℂ => z-a) (ball 0 1) := by fun_prop
  have hden : DifferentiableOn ℂ (fun z : ℂ => 1-(starRingEnd ℂ a)*z) (ball 0 1) := by fun_prop
  exact hnum.div hden fun z hz => disk_shift_den_ne (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz)

open Lean Elab Command in
run_cmd do
  for n in [``barrier_disk_shift_mapsTo, ``barrier_disk_shift_differentiable] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
