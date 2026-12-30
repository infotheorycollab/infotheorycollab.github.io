import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.MainBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Competitive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def massLimit (q : Weight) := 20*q.val*(ell q)^2

def costError (q : Weight) :=
  8*q.val + massLimit q*(10*ell q+3)

theorem upper_gain {q : Weight} (H : Tiny q) {R : GroupPMF ℤ}
    (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) (hg : 0 ≤ gain q R)
    (hm : massLimit q < 1) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v = 1)
    (ht : 2*(-log u) ≤ slope q*(-log (massLimit q))) :
    gain q R ≤ q.val^2*(-log v + costError q) := by
  have hp := H.pos
  have hl := H.lp
  have hk := H.quarter
  have hm' : R.entropy < massLimit q := gain_localizes H hr hz hg
  have h₀ := R.entropy_nonneg.trans_lt hm'
  obtain ⟨r,hr'⟩ := dominant_atom hr hm'
  have hh : 0 < R.pmf r := by linarith
  have hn : r ≠ 0 := by intro h; rw [h,hz] at hh; exact lt_irrefl _ hh
  have h₂ := (plus_hidden q hp hk hr hh (by omega : r+r ≠ 0)).2
  have h₃ := minus_error q hp hk hr hz hh
  have hs := H.slope_bounds.2.2
  have h₄ := (gain_bounds q hp hk hr hz hs).1
  have ha := main_bound q (R := R) hn hu hv he
  have hb := tail_cost hr r h₀ (by linarith)
  have hc : 2*(1-R.pmf r)*(-log u) ≤ slope q*R.entropy := by
    linarith only [mul_le_mul_of_nonneg_left hb hs.1,
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (R.le_one r))]
  have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ q.val*(1-q.val) by nlinarith)
  have hf := mul_le_mul_of_nonneg_right (show 1-R.pmf r ≤ massLimit q by linarith)
    (show 0 ≤ q.val^2*(10*ell q+2) by positivity)
  unfold costError
  simp only [ell] at h₂ h₃ hf ⊢
  linarith only [h₂,h₃,h₄,ha,hd,hf,mul_le_mul_of_nonneg_left hm'.le (sq_nonneg q.val)]

open Lean in
run_cmd do
  for n in #[``massLimit, ``costError, ``upper_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
