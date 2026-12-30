import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Operational
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tensor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def best (x : X) := Finset.univ.inf' Finset.univ_nonempty (d x)
def floorLoss := ∑ x, p.pmf x * best d x

theorem best_avg (n : ℕ) :
    ∑ x, (iidDist p n).pmf x * ∑ i, best d (x i) = (n:ℝ)*floorLoss p d := by
  have h := Product.additive (r := fun _ : Fin n => p.pmf)
    (fun _ => ⟨p.nonneg,p.sum_one⟩) (fun _ => best d)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

theorem floor_le (n : ℕ) (f : Word X n → Word Z n → Word Y n) :
    (n:ℝ)*floorLoss p d ≤ loss p W d n f := by
  rw [← best_avg]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((iidDist p _).nonneg x)
  calc
    _ = ∑ z, (Block.channel n W x).pmf z * ∑ i, best d (x i) := by
      rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ ((Block.channel n W x).nonneg z)
      exact Finset.sum_le_sum fun i _ =>
        Finset.inf'_le _ (Finset.mem_univ (f x z i))

theorem floor_eq (n : ℕ) :
    ∃ g : X → Y, loss p W d n (fun x _ i => g (x i)) = (n:ℝ)*floorLoss p d := by
  choose g _ hg using fun x => Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
  refine ⟨g,?_⟩
  rw [← best_avg]
  unfold loss
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]
  exact congrArg (fun a => (iidDist p n).pmf x * a)
    (Finset.sum_congr rfl fun i _ => (hg (x i)).symm)

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.best_avg, ``Operational.floor_le, ``Operational.floor_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
