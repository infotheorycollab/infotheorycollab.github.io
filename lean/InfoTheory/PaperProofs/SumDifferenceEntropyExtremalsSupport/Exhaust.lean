import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Reduction
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

structure Exhaustion (P : GroupPMF G) where
  sets : ℕ → Finset G
  mono : Monotone sets
  cover : ∀ x ∈ P.support, ∃ n, x ∈ sets n
  pos : ∀ n, 0 < ∑ x ∈ sets n, P.pmf x

theorem exhaustion (P : GroupPMF G) : Nonempty (Exhaustion P) := by
  have hn : P.support.Nonempty := by
    by_contra h
    have hz (x : G) := P.pmf_eq_zero_of_not_mem_support (x := x) (fun hx => h ⟨x,hx⟩)
    have hu := P.tsum_one
    simp [hz] at hu
  obtain ⟨f,hf⟩ := P.support_countable.exists_eq_range hn
  refine ⟨⟨fun n => (Finset.range (n+1)).image f,?_,?_,?_⟩⟩
  · intro a b hab
    exact Finset.image_subset_image (Finset.range_mono (by omega))
  · intro x hx
    rw [hf] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩⟩
  intro n
  have hp : f 0 ∈ P.support := by rw [hf]; exact Set.mem_range_self 0
  exact lt_of_lt_of_le (show 0 < P.pmf (f 0) from hp)
    (Finset.single_le_sum (fun x _ => P.nonneg x)
      (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩))

namespace Exhaustion
variable {P : GroupPMF G} (E : Exhaustion P)

def law (n : ℕ) := condPMF P (E.sets n) (E.pos n)

theorem finite (n : ℕ) : (E.law n).HasFiniteSupport := by
  apply (E.sets n).finite_toSet.subset
  intro x hx
  by_contra h
  have h' : x ∉ E.sets n := h
  have h₁ : 0 < (E.law n).pmf x := hx
  simp [law,condPMF,h'] at h₁

end Exhaustion

open Lean in
run_cmd do
  for n in #[``exhaustion, ``Exhaustion.law, ``Exhaustion.finite] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
