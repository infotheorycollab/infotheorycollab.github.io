import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Size
import Mathlib.Analysis.SpecialFunctions.Exp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem pair_budget {M q t E L : ℝ} (hm : 0 < M) (hq : 0 < q) (ht : 0 < t)
    (hd : 12*t^5 ≤ M*(1/q)) (he : 12*t^5*E ≤ M^2) (hl : 12*t^5*L ≤ q) :
    4*(M*(1/q) + E*(1/q^2) + M^2*(L*(1/q^3))) ≤ (M*(1/q))^2/t^5 := by
  have h₁ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ M*(1/q))
  have h₂ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/q^2)
  have h₃ := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ M^2*(1/q^3))
  have h : q*(M^2*(1/q^3)) = (M*(1/q))^2 := by field_simp
  rw [h] at h₃
  rw [show M^2*(1/q^2) = (M*(1/q))^2 by field_simp] at h₂
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂,h₃]

theorem bad_budget {M a c t h n δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hm : exp (n*h)/a ≤ M) (hd : 12*t^5*c*a^2 ≤ exp (n*δ)) :
    12*t^5*(c*exp (n*(2*h-δ))) ≤ M^2 := by
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
  rw [show n*(2*h-δ) = n*h+n*h-n*δ by ring, exp_sub,exp_add]
  field_simp
  linarith only [hd]

theorem rival_budget {M b q t h n u : ℝ} (hm : 0 < M) (hb : 0 < b)
    (ht : 0 < t) (hq : 0 < q) (hu : M ≤ exp (n*h))
    (hl : 12*t^5*b*(M*(1/q)) ≤ exp (n*u)) :
    12*t^5*(M^2*(b/exp (n*(h+u)))) ≤ q := by
  rw [mul_add,exp_add]
  have h₁ := mul_le_mul hl hu (by positivity) (by positivity)
  field_simp at h₁ ⊢
  linarith only [h₁]

open Lean in
run_cmd do
  for n in #[``pair_budget, ``bad_budget, ``rival_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
