import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.GainRatio
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ThreeGain
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TwoPoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

local instance (priority := high) decEqIntThird : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)

theorem two_ratio {q : Weight} (H : Tiny q) :
    |1-rho (P₂ q)-slope q| ≤ 80*q.val/(ell q)^2 := by
  have h := H.pos
  have hl := H.lp
  have hr := point_finite (1:ℤ)
  have hz : (dirac (1:ℤ)).pmf 0 = 0 := by norm_num [dirac]
  have he := gain_ratio H hr hz (by rw [point_entropy]; norm_num) (c := 0) (by norm_num)
  simp only [mul_zero,sub_zero,zero_mul,zero_div] at he
  apply he
  rw [abs_of_nonneg (two_gain H).1]
  linarith only [mul_le_mul_of_nonneg_right (two_gain H).2 hl.le,
    mul_le_mul_of_nonneg_left H.qL (sq_nonneg q.val),sq_nonneg q.val]

theorem three_ratio {q : Weight} (H : Tiny q) :
    |1-rho (P₃ q)-slope q - log 2*q.val/ell q| ≤ 80*q.val/(ell q)^2 :=
  gain_ratio H (three_finite q) (three_zero q) (three_size H).2.2
    (by rw [abs_le]; constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]) (three_gain H)

theorem explicit_expansions {q : Weight} (H : Tiny q) :
    |rho (P₂ q) - (1-2*log 2/(ell q+1)+2*q.val-(2*log 2+1)*q.val/ell q)| ≤
      280*q.val/(ell q)^2 ∧
    |rho (P₂ q) - rho (P₃ q) - log 2*q.val/ell q| ≤ 160*q.val/(ell q)^2 := by
  have h₁ := abs_le.mp H.expansion
  have h₂ := abs_le.mp (two_ratio H)
  have h₃ := abs_le.mp (three_ratio H)
  simp only [approxSlope,div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

open Lean in
run_cmd do
  for n in #[``two_ratio, ``three_ratio, ``explicit_expansions] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
