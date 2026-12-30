import Mathlib.Analysis.Convex.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Binary

/-- The central chord gives a minimum at one half. A second chord
from the origin then supplies strict positivity on the outer interval. -/
theorem sign_change {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hl : c < 1/2)
    (hf : Continuous f) (hs : ∀ x, f (1-x) = f x)
    (hz : f 0 = 0) (hm : 0 < f (1/2))
    (hneg : ∀ x ∈ Ioo 0 c, deriv^[2] f x < 0)
    (hpos : ∀ x ∈ Ioo c (1-c), 0 < deriv^[2] f x) :
    ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x := by
  have hv := (strictConvexOn_of_deriv2_pos (convex_Icc c (1-c)) hf.continuousOn
    (by rw [interior_Icc]; exact hpos)).convexOn
  have ha := (strictConcaveOn_of_deriv2_neg (convex_Icc 0 c) hf.continuousOn
    (by rw [interior_Icc]; exact hneg)).concaveOn
  have middle (x : ℝ) (hx : c ≤ x) (hy : x ≤ 1-c) : 0 < f x := by
    have he := hv.2 (show x ∈ Icc c (1-c) from ⟨hx,hy⟩)
      (show 1-x ∈ Icc c (1-c) from ⟨by linarith,by linarith⟩)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,hs] at he
    rw [show (1:ℝ)/2*x+1/2*(1-x) = 1/2 by ring] at he
    linarith
  have left (x : ℝ) (hx : 0 < x) (hy : x ≤ c) : 0 < f x := by
    have he := ha.2 (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le)
      (sub_nonneg.mpr ((div_le_one hc).mpr hy)) (div_pos hx hc).le (sub_add_cancel _ _)
    simp only [smul_eq_mul,hz,mul_zero,zero_add,div_mul_cancel₀ _ hc.ne'] at he
    exact (mul_pos (div_pos hx hc) (middle c le_rfl (by linarith))).trans_le he
  intro x hx
  rcases le_total x c with h|h
  · exact left x hx.1 h
  rcases le_total x (1-c) with k|k
  · exact middle x h k
  rw [← hs x]
  exact left _ (sub_pos.mpr hx.2) (by linarith)

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.sign_change] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
