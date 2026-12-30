import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tiny
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
local instance (priority := high) decEqIntThreeTail : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
variable {α G : Type} [AddCommGroup G]

def halfWeight (q : Weight) : Weight :=
  ⟨q.val/2,by constructor <;> linarith [q.property.1,q.property.2]⟩

def R₃ (q : Weight) := mix (halfWeight q) (dirac (1:ℤ)) (dirac 2)
def P₃ (q : Weight) := spike q (R₃ q)

theorem three_finite (q : Weight) : (R₃ q).HasFiniteEntropy :=
  mix_finite _ (point_finite _) (point_finite _)

theorem three_zero (q : Weight) : (R₃ q).pmf 0 = 0 := by norm_num [R₃,mix,dirac]
theorem three_one (q : Weight) : (R₃ q).pmf 1 = 1-q.val/2 := by norm_num [R₃,mix,dirac,halfWeight]
theorem three_two (q : Weight) : (R₃ q).pmf 2 = q.val/2 := by norm_num [R₃,mix,dirac,halfWeight]

theorem three_J (q : Weight) : J (R₃ q) = log 2 := by
  have hd (i : ℤ) : (R₃ q).pmf i = 0 ∨ (reflect (R₃ q)).pmf i = 0 := by
    rcases le_total i 0 with h|h
    · left
      simp [R₃,mix,dirac,show i ≠ 1 by omega,show i ≠ 2 by omega]
    right
    have h₁ : -i ≠ 1 := by omega
    have h₂ : -i ≠ 2 := by omega
    simp only [reflect,R₃,mix,dirac,ite_eq_right h₁,ite_eq_right h₂,mul_zero,add_zero]
  rw [J,entropy_disjoint half (three_finite q) (reflect_finite (three_finite q)) hd,
    reflect_entropy,show binEnt half.val = log 2 from binEnt_half]
  ring

theorem three_H (q : Weight) : (R₃ q).entropy = binEnt (q.val/2) := by
  have h (i : ℤ) : (dirac (1:ℤ)).pmf i = 0 ∨ (dirac (2:ℤ)).pmf i = 0 := by
    by_cases hi : i = 1 <;> simp [dirac,hi]
  rw [R₃,entropy_disjoint _ (point_finite _) (point_finite _) h,point_entropy,point_entropy,
    mul_zero,mul_zero,zero_add,zero_add]
  rfl

open Lean in
run_cmd do
  for n in #[``halfWeight, ``R₃, ``P₃, ``three_finite, ``three_zero, ``three_one, ``three_two, ``three_J, ``three_H] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
