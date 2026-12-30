import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Curvature
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set

theorem continuous_curvature (q : ℝ) :
    ContinuousOn (fun p => curvature p q) (Ioo (0:ℝ) 1) := by
  unfold curvature
  refine ContinuousOn.div (f := fun x : ℝ => max (x-q) 0) (g := fun x : ℝ => x^2*(1-x)*log 2) ?_ ?_ ?_
  · exact ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  · exact (((continuous_id.pow 2).mul (continuous_const.sub continuous_id)).mul continuous_const).continuousOn
  intro x hx
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx.1.ne') (sub_pos.mpr hx.2).ne')
    (log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem smooth (q : ℝ) :
    ContDiffOn ℝ 2 (fun p => F p q) (Ioo (0:ℝ) 1) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (has_slope hx q).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (dd hx q).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  exact (continuous_curvature q).neg.congr (fun _ hx => (dd hx q).deriv)

def coeff := 9/(8*log 2)

theorem coeff_pos : 0 < coeff := by
  unfold coeff
  have := log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem curvature_bound {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    6 * coeff * max (p-q) 0 ≤ curvature p q := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ha := hp.1
  have hb := sub_pos.mpr hp.2
  rw [curvature,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right (denominator ha) (le_max_right (p-q) 0)
  unfold coeff
  field_simp
  <;> linarith only [h]

theorem concave {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun p => F p q) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (slice hq)
  · rw [interior_Icc]
    exact fun _ hx => (has_slope hx q).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ hx => (dd hx q).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [Function.iterate_succ_apply',Function.iterate_one,(dd hx q).deriv]
  exact neg_nonpos.mpr ((mul_nonneg (mul_nonneg (by norm_num) coeff_pos.le)
    (le_max_right _ _)).trans (curvature_bound hx q))

open Lean in
run_cmd do
  for n in #[``continuous_curvature, ``smooth, ``coeff_pos, ``curvature_bound, ``concave] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
