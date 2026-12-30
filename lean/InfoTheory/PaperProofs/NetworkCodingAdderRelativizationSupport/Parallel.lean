import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Corner
import Mathlib.Data.Fintype.EquivFin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

variable {n M : ℕ} {L : Fin n → ℕ}

def joined (f : α → ∀ i, Bits (L i)) : α → Bits (∑ i, L i) :=
  let e : (Σ i, Fin (L i)) ≃ Fin (∑ i, L i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  fun x j => f x (e.symm j).1 (e.symm j).2

theorem joined_eq {f : α → ∀ i, Bits (L i)} {g : β → ∀ i, Bits (L i)}
    {x u : α} {y v : β}
    (h : addWord (joined f x) (joined g y) = addWord (joined f u) (joined g v)) (i : Fin n) :
    addWord (f x i) (g y i) = addWord (f u i) (g v i) := by
  let e : (Σ i, Fin (L i)) ≃ Fin (∑ i, L i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  funext j
  have he := congrFun h (e ⟨i,j⟩)
  let test (z : Σ i, Fin (L i)) := addWord (f x z.1) (g y z.1) z.2 =
    addWord (f u z.1) (g v z.1) z.2
  change test (e.symm (e ⟨i,j⟩)) at he
  rw [e.symm_apply_apply] at he
  exact he

theorem parallel_bound (external : AKKN) (ht : 0 < ∑ i, L i) (hm : 0 < M)
    (f : Fin M × Fin M → ∀ i, Bits (L i)) (g : Fin M → ∀ i, Bits (L i))
    {W : Fin n → Type} (observe : ∀ i, (Fin (L i) → ℕ) → W i)
    (post : (∀ i, W i) → (Fin M × Fin M) × Fin M)
    (hd : ∀ x y, post (fun i => observe i (addWord (f x i) (g y i))) = (x,y)) :
    rate (∑ i, L i) M ≤ threshold := by
  apply corner external ht hm (f := joined f) (g := joined g)
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
  exact (hd x y).symm.trans ((congrArg post (funext fun i =>
    congrArg (observe i) (joined_eq h i))).trans (hd u v))

open Lean in
run_cmd do
  for n in #[``joined, ``joined_eq, ``parallel_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
