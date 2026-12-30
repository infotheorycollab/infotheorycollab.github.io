import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GroupWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameLoss
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

open Translation (row row_pos energyAt cost uniform_pos)
open Observation (effective effective_pos)
variable (hr : ρ ∈ Interior)

def joinGroups (g : Fin n → ι) (w : ι → α → Word n) (x : ι → α) : Word n :=
  fun j => w (g j) (x (g j)) j

def subword (g : Fin n → ι) (w : ι → α → Word n) (i : ι) (x : α) : Word (size g i) :=
  w i x ∘ pick g i

theorem row_groups (g : Fin n → ι) (w : ι → α → Word n) (x : ι → α) (y : Word n) :
    (row hr (joinGroups g w x)).pmf y =
      ∏ i, (row hr (subword g w i (x i))).pmf (partitions g y i) := by
  simp only [row,InfoTheory.Bridge.dmcRow,DMC.power]
  rw [group_prod g]
  simp only [joinGroups,pick_group,subword,partitions_apply,Function.comp_apply]

theorem fair_groups (g : Fin n → ι) (y : Word n) :
    ProbDist.uniform.pmf y = ∏ i, ProbDist.uniform.pmf (partitions g y i) := by
  have he {k} (z : Word k) : ProbDist.uniform.pmf z = ∏ _ : Fin k, (1/2:ℝ) := by
    simp [ProbDist.uniform,Word,Fintype.card_fun]
  simp_rw [he]
  exact group_prod g (fun _ => 1/2)

theorem effective_groups (g : Fin n → ι) (w : ι → α → Word n) (P : ι → ProbDist α)
    (y : Word n) :
    (effective hr (arrayLaw P) (joinGroups g w)).pmf y =
      ∏ i, (effective hr (P i) (subword g w i)).pmf (partitions g y i) := by
  simp only [effective,row_groups]
  exact array_product P (fun i a => (row hr (subword g w i a)).pmf (partitions g y i))

theorem energy_groups (g : Fin n → ι) (w : ι → α → Word n) (P : ι → ProbDist α) :
    energyAt hr (arrayLaw P) (joinGroups g w) = ∑ i, energyAt hr (P i) (subword g w i) := by
  let Q := fun i => effective hr (P i) (subword g w i)
  let f := fun (i : ι) (y : Word (size g i)) => log ((Q i).pmf y / ProbDist.uniform.pmf y)
  have he (y : Word n) :
      log ((effective hr (arrayLaw P) (joinGroups g w)).pmf y / ProbDist.uniform.pmf y) =
        ∑ i, f i (partitions g y i) := by
    rw [effective_groups,fair_groups g,← Finset.prod_div_distrib,
      Real.log_prod (fun i _ => (div_pos (effective_pos hr _ _ _)
        (uniform_pos (partitions g y i))).ne')]
  unfold energyAt cost
  simp_rw [he,effective_groups]
  rw [Equiv.sum_comp (partitions g) (fun y => (∏ i, (Q i).pmf (y i)) * ∑ i, f i (y i))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => marginal Q f i

end

run_cmd do
  for result in #[``row_groups, ``fair_groups, ``effective_groups, ``energy_groups] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
