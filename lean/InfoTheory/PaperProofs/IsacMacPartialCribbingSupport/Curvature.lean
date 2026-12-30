import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FirstDerivative
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

def curvature (p q : ℝ) := max (p-q) 0 / (p^2*(1-p)*log 2)

theorem rightDD {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun x => rightSlope x q) (-(p-q)/(p^2*(1-p)*log 2)) p := by
  have h := hp.1.ne'
  have h' := (sub_pos.mpr hp.2).ne'
  have h₁ := ((hasDerivAt_id' p).const_sub (1:ℝ)).log h'
  have h₂ := Real.hasDerivAt_log h
  have h₃ := (hasDerivAt_const p q).div (hasDerivAt_id' p) h
  apply HasDerivAt.congr_deriv (((((h₁.sub h₂).const_mul (1-q)).sub h₃).add_const q).div_const (log 2))
  have hl := (log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  field_simp
  <;> ring

theorem has_curvature {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun x => slope x q) (-curvature p q) p := by
  have hl := hasDerivAt_const p (leftSlope q)
  rcases lt_trichotomy p q with h|h|h
  · rw [curvature,max_eq_right (sub_nonpos.mpr h.le),zero_div,neg_zero]
    exact hl.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun x hx =>
      if_neg (not_le.mpr hx))
  · subst q
    rw [curvature,sub_self,max_self,zero_div,neg_zero]
    have hr := rightDD hp p
    rw [sub_self,neg_zero,zero_div] at hr
    apply glue hl hr
    · intro t ht
      rcases ht.eq_or_lt with rfl|h
      · exact (if_pos le_rfl).trans (match_slope hp.1)
      exact if_neg h.not_ge
    exact fun _ hx => if_pos hx
  · rw [curvature,max_eq_left (sub_nonneg.mpr h.le),← neg_div]
    exact (rightDD hp q).congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun _ hx =>
      if_pos (le_of_lt hx))

theorem dd {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (deriv fun x => F x q) (-curvature p q) p := by
  apply (has_curvature hp q).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
  exact (has_slope ht q).deriv

open Lean in
run_cmd do
  for n in #[``rightDD, ``has_curvature, ``dd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
