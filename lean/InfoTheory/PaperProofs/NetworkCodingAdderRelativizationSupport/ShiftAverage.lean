import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Fibers
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {α G : Type} [AddCommGroup G] [Fintype G]

def hits (E : Finset (α × G)) (B : Finset G) (g : G) :=
  E.filter fun p => p.2 - g ∈ B

theorem shift_average (E : Finset (α × G)) (B : Finset G) :
    ∑ g : G, (hits E B g).card = E.card * B.card := by
  have h (p : α × G) : (univ.filter fun g => p.2 - g ∈ B).card = B.card := by
    apply card_bij (fun g _ => p.2 - g)
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun _ _ _ _ he => sub_right_inj.mp he
    intro b hb
    exact ⟨p.2-b,mem_filter.mpr ⟨mem_univ _,by simpa⟩,sub_sub_cancel _ _⟩
  have row (g : G) : (hits E B g).card = ∑ p ∈ E, (if p.2 - g ∈ B then 1 else 0 : ℕ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp only [row]
  rw [sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h]

theorem few_hits [Fintype α] (E : Finset (α × G)) (B : Finset G)
    (he : 2*(E.card*B.card) ≤ Fintype.card G * Fintype.card α) :
    ∃ g : G, 2*(hits E B g).card ≤ Fintype.card α := by
  by_contra h
  have hh : ∀ g : G, Fintype.card α < 2*(hits E B g).card :=
    fun g => lt_of_not_ge fun hg => h ⟨g,hg⟩
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hh g)
  rw [← mul_sum,shift_average,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hs
  exact he.not_gt hs

open Lean in
run_cmd do
  for n in #[``hits, ``shift_average, ``few_hits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
