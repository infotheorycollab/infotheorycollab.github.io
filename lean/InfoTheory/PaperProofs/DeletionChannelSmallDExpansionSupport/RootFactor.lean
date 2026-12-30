import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RootWindow

/-! Rescale the real zero to −1. Schwarz's lemma bounds the analytic quotient directly, including its value at that zero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Metric

variable {F : ℂ → ℂ} {ε : ℝ}

theorem RootWindow.factor (h : RootWindow F ε) :
    ∃ s : ℝ, 0 < s ∧ |s-1| ≤ ε ∧ ∃ H : ℂ → ℂ, NearUnit H ∧
      ∀ z : ℂ, F (s*z) = (z+1)*H z := by
  obtain ⟨s,hs,hu,he,hr⟩ := h.real_zero
  let E := fun z : ℂ => F (s*z)-(z+1)
  let H := fun z : ℂ => 1 + dslope E (-1) z
  have hz : E (-1) = 0 := by simp [E,hr]
  have hf (z : ℂ) : F (s*z) = (z+1)*H z := by
    have ht := sub_smul_dslope E (-1) z
    rw [sub_neg_eq_add,smul_eq_mul,hz,sub_zero] at ht
    rw [show H z = 1+dslope E (-1) z from rfl,mul_add,mul_one,ht]
    unfold E
    ring
  have hb (z : ℂ) (hz' : z ∈ ball (-1:ℂ) 4) : ‖z‖ ≤ 5 ∧ ‖(s:ℂ)*z‖ ≤ 10 := by
    have ha := mem_ball_iff_norm.mp hz'
    have hv : ‖z‖ ≤ 5 := by
      have ht := norm_sub_norm_le z (-1)
      rw [norm_neg,norm_one] at ht
      linarith
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact ⟨hv,(mul_le_mul hu hv (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have ha : AnalyticOnNhd ℂ E (ball (-1:ℂ) 4) := by
    intro z hz'
    have hd : AnalyticAt ℂ (fun x : ℂ => s*x) z := analyticAt_const.mul analyticAt_id
    exact ((h.analytic _ (hb z hz').2).comp (f := fun x : ℂ => s*x) hd).sub
      (analyticAt_id.add analyticAt_const)
  have hm : Set.MapsTo E (ball (-1:ℂ) 4) (closedBall (E (-1)) 1) := by
    intro z hz'
    rw [mem_closedBall,hz,dist_zero_right]
    have ht : ‖(s:ℂ)-1‖ ≤ 1/8 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact he.trans h.error
    rw [show E z = (F (s*z)-(s*z+1)) + ((s:ℂ)-1)*z by unfold E; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add ((h.close _ (hb z hz').2).trans h.error)
      (mul_le_mul ht (hb z hz').1 (norm_nonneg _) (by norm_num))).trans (by norm_num)
  have hi (z) (hz' : z ∈ disk2) : z ∈ ball (-1:ℂ) 4 := by
    rw [mem_ball_iff_norm]
    have hh := norm_sub_le z (-1)
    rw [norm_neg,norm_one] at hh
    linarith [show ‖z‖ ≤ 2 from hz']
  refine ⟨s,hs,he,H,⟨fun z hz' => analyticAt_const.add ((ha z (hi z hz')).dslope _),?_,?_⟩,hf⟩
  · simpa [h.value] using (hf 0).symm
  intro z hz'
  rw [show H z = 1+dslope E (-1) z from rfl,add_sub_cancel_left]
  exact Complex.norm_dslope_le_div_of_mapsTo_ball ha.differentiableOn hm (hi z hz')

open Lean in
run_cmd do
  for nm in #[``RootWindow.factor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
