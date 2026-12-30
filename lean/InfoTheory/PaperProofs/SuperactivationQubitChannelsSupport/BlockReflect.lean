import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSymmetry
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]

open MeasureTheory intervalIntegral

theorem reflect {F g : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, F (1-s) = F s)
    (hi : IntervalIntegrable (fun s => g s ^ 2 * F s) volume 0 1) :
    (∫ s in (0:ℝ)..1, (g s ^ 2 + g (1-s) ^ 2)*F s) =
    2 * (∫ s in (0:ℝ)..1, g s ^ 2 * F s) := by
  let f := fun s => g s ^ 2 * F s
  have hr : IntervalIntegrable (fun s => f (1-s)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using ((show IntervalIntegrable f volume 0 1 from hi).comp_sub_left 1).symm
  have he : EqOn (fun s => (g s ^ 2 + g (1-s) ^ 2)*F s)
      (fun s => f s + f (1-s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [f,hf s hs,add_mul]
  rw [integral_congr he,integral_add (show IntervalIntegrable f volume 0 1 from hi) hr,
    integral_comp_sub_left f,sub_self,sub_zero,two_mul]
  <;> rfl

end Block
open Lean in
run_cmd do
  for n in #[``Block.reflect] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
