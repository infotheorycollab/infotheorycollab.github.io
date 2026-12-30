import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem local_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : ℝ) :
    u*(x-y) - u^2/2*(x+y) ≤
    2*entTerm ((x+y)/2) - entTerm x - entTerm y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · rw [show x = 0 by linarith,show y = 0 by linarith]
    simp [entTerm_zero]
  let m := (x+y)/2
  have hm : 0 < m := half_pos h
  have h₁ := tangent hx (show 0 < m*exp (u-u^2/2) by positivity)
  have h₂ := tangent hy (show 0 < m*exp (-u-u^2/2) by positivity)
  rw [log_mul hm.ne' (exp_pos _).ne',log_exp] at h₁ h₂
  have hc := cosh_le_exp_half_sq u
  rw [cosh_eq] at hc
  have hs : exp (u-u^2/2) + exp (-u-u^2/2) ≤ 2 := by
    rw [exp_sub,exp_sub,← add_div,div_le_iff₀ (exp_pos _)]
    linarith
  have hm' : entTerm m = -m*log m := by rw [entTerm, ite_eq_right hm.not_ge]
  have hh := mul_le_mul_of_nonneg_left hs hm.le
  unfold m at *
  linarith only [hh,hm',h₁,h₂]

theorem abs_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : ℝ) :
    u*|x-y| - u^2/2*(x+y) ≤
    2*entTerm ((x+y)/2) - entTerm x - entTerm y := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact local_gap hx hy u
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [local_gap hx hy (-u)]

open Lean in
run_cmd do
  for n in #[``local_gap, ``abs_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
