import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ScaleD
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
local instance (priority := high) decEqIntTwoPoint : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
variable {α G : Type} [AddCommGroup G]

def P₂ (q : Weight) := spike q (dirac (1:ℤ))

theorem two_hidden {q : Weight} (H : Tiny q) :
    hidden q (dirac (1:ℤ)) ≤ 2*q.val^3 := by
  have he := (plus_hidden q H.pos H.quarter (point_finite (1:ℤ))
    (show 0 < (dirac (1:ℤ)).pmf 1 by simp [dirac]) (by norm_num)).2
  have hm : mainOverlap q (dirac (1:ℤ)) 1 = 0 := by
    have h : (dirac (1:ℤ)).pmf (1+1) = 0 := by norm_num [dirac]
    rw [mainOverlap,h,mul_zero,overlap,entTerm_zero,zero_add,zero_add,sub_self]
  simpa only [hm,show (dirac (1:ℤ)).pmf 1 = 1 by simp [dirac],sub_self,mul_zero,
    zero_mul,zero_add,add_zero] using he

theorem two_gain {q : Weight} (H : Tiny q) :
    0 ≤ gain q (dirac (1:ℤ)) ∧ gain q (dirac (1:ℤ)) ≤ 8*q.val^3 := by
  have hz : (dirac (1:ℤ)).pmf 0 = 0 := by norm_num [dirac]
  have hr := point_finite (1:ℤ)
  obtain ⟨hu,hl⟩ := gain_bounds q H.pos H.quarter hr hz H.slope_bounds.2.2
  have he := minus_error q H.pos H.quarter hr hz
    (show 0 < (dirac (1:ℤ)).pmf 1 by simp [dirac])
  have hi := hl (J_point (by norm_num : (1:ℤ) ≠ -1))
  have hn : 0 ≤ hidden q (dirac (1:ℤ)) := sub_nonneg.mpr (error_bounds q hr hr).2
  rw [show (dirac (1:ℤ)).pmf 1 = 1 by simp [dirac]] at he
  rw [point_entropy] at hu hi
  constructor <;> linarith only [hi,hn,hu,he,two_hidden H]

open Lean in
run_cmd do
  for n in #[``P₂, ``two_hidden, ``two_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
