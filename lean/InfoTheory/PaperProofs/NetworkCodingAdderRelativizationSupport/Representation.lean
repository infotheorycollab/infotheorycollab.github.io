import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Quasi
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Cosets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

/-- Surjectivity represents source independence. Equalities of all symbols,
including sources, are exactly the left-coset relations after relabeling. -/
def GroupCode (e : Encoder N M cap) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (p : G → Msg K M)
    (H : Wire V K → Subgroup G), Function.Surjective p ∧
      ∀ i x y, symbol e (p x) i = symbol e (p y) i ↔ coset (H i) x y

theorem group_quasi (h : GroupCode e) : Quasi e := by
  obtain ⟨G,g,f,p,H,hp,hs⟩ := h
  let r := Function.surjInv hp
  have hr : ∀ x, p (r x) = x := Function.surjInv_eq hp
  let act (a : G) (x : Msg K M) := p (a * r x)
  have he (a : G) (x y : Msg K M) (i : Wire V K) :
      symbol e (act a x) i = symbol e (act a y) i ↔ symbol e x i = symbol e y i := by
    unfold act
    rw [hs,coset,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    change coset (H i) (r x) (r y) ↔ _
    rw [← hs,hr,hr]
  have hi (a : G) : Function.Injective (act a) := by
    intro x y hxy
    funext i
    exact Fin.ext ((he a x y (.inl i)).mp (by rw [hxy]))
  intro I
  have le (x y : Msg K M) : (fiber (agrees e I) x).card ≤ (fiber (agrees e I) y).card := by
    let a := r y * (r x)⁻¹
    have ha : act a x = y := by simp [act,a,hr]
    apply card_le_card_of_injOn (act a) _ (hi a).injOn
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun i hI => ?_⟩
    exact (congrArg (fun u => symbol e u i) ha.symm).trans
      ((he a x z i).mpr ((mem_filter.mp hz).2 i hI))
  exact ⟨_,fun x => le_antisymm (le x (p 1)) (le (p 1) x)⟩

open Lean in
run_cmd do
  for n in #[``GroupCode, ``group_quasi] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
