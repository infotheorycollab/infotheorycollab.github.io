import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Hash
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

theorem kernel_count (f : A →+ B) (hf : Function.Surjective f) :
    (Finset.univ.filter (fun a => f a = 0)).card * Fintype.card B = Fintype.card A := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective hf
  have he : (Finset.univ.filter (fun a => f a = 0)).card = Nat.card f.ker := by
    rw [← Fintype.card_subtype]
    exact (Nat.card_eq_fintype_card (α := {a : A // f a = 0})).symm
  rw [he,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  exact h

theorem kernel_sum (f : A →+ B) (hf : Function.Surjective f) (p : A → Prop)
    [DecidablePred p] (hp : ∀ a, p a ↔ f a = 0) :
    (∑ a, if p a then (1:ℕ) else 0) * Fintype.card B = Fintype.card A := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have he : Finset.univ.filter p = Finset.univ.filter (fun a => f a = 0) := by
    ext a
    simp [hp]
  rw [he,kernel_count f hf]

open Lean in
run_cmd do
  for n in #[``kernel_count, ``kernel_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
