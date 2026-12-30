import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Exhaust
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {β : Type} {P : GroupPMF α} {S : Finset α} (hp : P.support ⊆ (S : Set α))
include hp

theorem map_mass (f : α → β) (y : β) :
    (P.map f).pmf y = ∑ x ∈ S, if f x = y then P.pmf x else 0 := by
  apply tsum_eq_sum
  intro x hx
  simp [P.pmf_eq_zero_of_not_mem_support (fun h => hx (hp h))]

theorem map_supp (f : α → β) : (P.map f).support ⊆ (S.image f : Set β) := by
  intro y hy
  by_contra hn
  have he : (P.map f).pmf y = 0 := by
    rw [map_mass hp]
    apply Finset.sum_eq_zero
    exact fun x hx => ite_eq_right (fun h => hn (Finset.mem_image.mpr ⟨x,hx,h⟩))
  exact (show 0 < (P.map f).pmf y from hy).ne' he

theorem map_expect (f : α → β) (g : β → ℝ) :
    ∑ y ∈ S.image f, (P.map f).pmf y * g y = ∑ x ∈ S, P.pmf x * g (f x) := by
  simp_rw [map_mass hp,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [ite_mul,Finset.mem_image_of_mem f hx]

theorem map_finite (f : α → β) : (P.map f).HasFiniteSupport :=
  (S.image f).finite_toSet.subset (map_supp hp f)

open Lean in
run_cmd do
  for n in #[``map_mass, ``map_supp, ``map_expect, ``map_finite] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
