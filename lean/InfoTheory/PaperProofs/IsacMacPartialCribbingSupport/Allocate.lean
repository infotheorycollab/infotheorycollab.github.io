import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Radio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open scoped Classical
namespace Stream
variable {M U J : Type} {b : ℕ} [Nonempty M]

def allocate (f : M ↪ (Fin b → U × J)) (u : U) (j : J) : Stream M U J b where
  seed := u
  fresh w
    | 0 => u
    | i+1 => if h : i < b then (f w ⟨i,h⟩).1 else u
  privatePart w i := if h : i < b then (f w ⟨i,h⟩).2 else j
  init _ := rfl
  finish _ := by simp
  recover := Function.invFun f
  correct w := by
    refine Eq.trans ?_ (Function.leftInverse_invFun f.injective w)
    apply congrArg (Function.invFun f)
    funext i
    simp [i.isLt]

theorem exists_of_card [Fintype M] [Fintype U] [Fintype J] (u : U) (j : J)
    (hc : Fintype.card M ≤ (Fintype.card U * Fintype.card J)^b) :
    Nonempty (Stream M U J b) := by
  have h : Fintype.card M ≤ Fintype.card (Fin b → U × J) := by
    simpa [Fintype.card_fun] using hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨allocate f u j⟩
end Stream
open Lean in
run_cmd do
  for n in #[``Stream.allocate, ``Stream.exists_of_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
