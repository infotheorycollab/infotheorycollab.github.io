import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Scatter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Block
variable {I J A : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype A]

theorem restrict_prod (P : I → ProbDist A) (f : J → I) (hf : Function.Injective f) (y : J → A) :
    (∑ x : I → A, if x ∘ f = y then ∏ i, (P i).pmf (x i) else 0) =
      ∏ j, (P (f j)).pmf (y j) := by
  let F (i : I) (a : A) := if ∀ j, f j = i → a = y j then (P i).pmf a else 0
  have he (x : I → A) :
      (if x ∘ f = y then ∏ i, (P i).pmf (x i) else 0) = ∏ i, F i (x i) := by
    unfold F
    rw [Fintype.prod_ite_zero]
    have iff : x ∘ f = y ↔ ∀ i j, f j = i → x i = y j :=
      ⟨fun h i j e => e ▸ congrFun h j, fun h => funext fun j => h _ j rfl⟩
    simp only [iff]
  simp_rw [he]
  rw [← Fintype.prod_sum F,← prod_subset (s₁:=univ.image f) (subset_univ _) ?_, prod_image hf.injOn]
  · apply prod_congr rfl
    intro j _
    simp [F,hf.eq_iff]
  · intro i _ hi
    have h : ∀ j, f j ≠ i := by simpa using hi
    simp [F,h,(P i).sum_one]
end Block
open Lean in
run_cmd do
  for n in #[``Block.restrict_prod] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
