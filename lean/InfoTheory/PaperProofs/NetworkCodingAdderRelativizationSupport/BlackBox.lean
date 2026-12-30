import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Parallel
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sources
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

def sinkVector {m : ℕ} {c : Edge 6} (a : Encoder star m c) (p : Triple m) : Fin 6 → ℕ :=
  fun w => a.send ((tuple m).symm p) w six.sink

theorem black_box (external : AKKN) {n : ℕ} {L m : Fin n → ℕ}
    (ht : 0 < ∑ i, L i) (hm : 0 < M) (hi : ∀ i, 0 < m i)
    (a : ∀ i, Encoder star (m i) (units 6 (L i))) (ha : ∀ i, six.prescribed (a i) (L i))
    (l : Fin M × Fin M → ∀ i, Fin (m i) × Fin (m i))
    (r : Fin M → ∀ i, Fin (m i)) (post : (Fin n → Fin 6 → ℕ) → Triple M)
    (hd : ∀ x y, post (fun i => sinkVector (a i) (l x i,r y i)) = (x,y)) :
    rate (∑ i, L i) M ≤ threshold := by
  choose f g h using fun i => six.inputs_factor (L i) (six_separate (a i)) (hi i)
  let A := fun x i => f i (l x i)
  let B := fun y i => g i (r y i)
  apply corner external ht hm (f := joined A) (g := joined B)
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
  apply (hd x y).symm.trans
  refine Eq.trans (congrArg post ?_) (hd u v)
  funext i w
  apply (six.forward (e := a i) (x := (tuple (m i)).symm (l x i,r y i))
    (y := (tuple (m i)).symm (l u i,r v i)) (ha i _ _ ?_)).1 w
  rw [h i,h i,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact joined_eq (f := A) (g := B) (x := x) (u := u) (y := y) (v := v) he i

open Lean in
run_cmd do
  for n in #[``sinkVector, ``black_box] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
