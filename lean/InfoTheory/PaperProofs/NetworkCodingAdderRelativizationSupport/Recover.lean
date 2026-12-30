import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

def compatible (e : Encoder N M cap) (S : Finset (Msg K M)) (v : Fin V)
    (inc : Fin V → ℕ) (x y : Msg K M) : Prop :=
  y ∈ S ∧ (∀ w, e.send y w v = inc w) ∧ ∀ i, N.src i = v → y i = x i

def recover (e : Encoder N M cap) (S : Finset (Msg K M)) (v : Fin V)
    (i : Fin K) (inc : Fin V → ℕ) (x : Msg K M) (hM : 0 < M) : Fin M :=
  if h : ∃ y, compatible e S v inc x y then h.choose i else ⟨0,hM⟩

theorem recover_local (e : Encoder N M cap) (S : Finset (Msg K M)) (v : Fin V)
    (i : Fin K) (inc : Fin V → ℕ) (x y : Msg K M) (hM : 0 < M)
    (h : ∀ j, N.src j = v → x j = y j) :
    recover e S v i inc x hM = recover e S v i inc y hM := by
  have he : compatible e S v inc x = compatible e S v inc y := by
    funext z
    apply propext
    exact ⟨fun a => ⟨a.1,a.2.1,fun j hj => (a.2.2 j hj).trans (h j hj)⟩,
      fun a => ⟨a.1,a.2.1,fun j hj => (a.2.2 j hj).trans (h j hj).symm⟩⟩
  exact congrArg (fun P : Msg K M → Prop =>
    if h : ∃ z, P z then h.choose i else (⟨0,hM⟩ : Fin M)) he

theorem recover_correct {S : Finset (Msg K M)} (h : Decodes e S) {x : Msg K M}
    (hx : x ∈ S) {v : Fin V} {i : Fin K} (hd : N.dem v i = true) (hM : 0 < M) :
    recover e S v i (fun w => e.send x w v) x hM = x i := by
  have he : ∃ y, compatible e S v (fun w => e.send x w v) x y :=
    ⟨x,hx,fun _ => rfl,fun _ _ => rfl⟩
  rw [recover,dite_eq_left he]
  exact h v i hd _ he.choose_spec.1 _ hx he.choose_spec.2

open Lean in
run_cmd do
  for n in #[``compatible, ``recover, ``recover_local, ``recover_correct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
