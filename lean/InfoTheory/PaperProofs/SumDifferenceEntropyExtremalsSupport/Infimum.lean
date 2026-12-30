import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def cmin (G : Type) [AddCommGroup G] := sInf (ratios G)
def opposite (s : Bool) := if s then 1/cmax ℤ else cmin ℤ

theorem ratios_nonneg : BddBelow (ratios G) := by
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨P,hp,hd,rfl⟩)
  · norm_num
  exact div_nonneg (sub_nonneg.mpr (entropy_conv_ge_left _ _ hp hp)) hd.le

theorem min_le {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    cmin G * minus P ≤ plus P := by
  rcases (minus_nonneg hp).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact sub_nonneg.mpr (entropy_conv_ge_left _ _ hp hp)
  apply (le_div_iff₀ h).mp
  exact csInf_le ratios_nonneg (show rho P ∈ ratios G from Or.inr ⟨P,hp,h,rfl⟩)

theorem inverse_max_le {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    (1/cmax G)*plus P ≤ minus P := by
  have h := excess hp
  rw [K,sub_mul,one_mul] at h
  linarith

open Lean in
run_cmd do
  for n in #[``cmin, ``opposite, ``ratios_nonneg, ``min_le, ``inverse_max_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
