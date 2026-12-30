import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Forward
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

def decodable (w : DataMap n p q t M) :=
  ∀ r : Terminal n, ∀ x y, (∀ j, listens G r j →
    ∀ k, w x ⟨j,k⟩ = w y ⟨j,k⟩) → x r.2 = y r.2

theorem realize (w : DataMap n p q t M) (hM : 0 < M) (hw : decodable G p q w) :
    Exact (dag G p q) t M := by
  letI : NeZero M := ⟨hM.ne'⟩
  let F := forwardCode G p q w
  let obs (a : Fin (size G p q)) (x : Fin n → Fin M) := fun c => F x c a
  refine ⟨F,fun a i inc _ => Function.invFun (obs a) inc i,
    dead w,causal w,by intros; rfl,?_⟩
  intro x a i hd
  obtain ⟨u,rfl⟩ := (number G p q).surjective a
  cases (dem G p q u i).mp hd with
  | ask r =>
    let a := number G p q (sink G p q r)
    let y := Function.invFun (obs a) (obs a x)
    have he : obs a y = obs a x := Function.invFun_eq ⟨x,rfl⟩
    apply hw r y x
    intro j hj k
    let z : Output G p q := ⟨(⟨j,k⟩,r),hj⟩
    have hi := congrFun he (number G p q (branch G p q z))
    change forwardCode G p q w y _ (number G p q (sink G p q z.val.2)) =
      forwardCode G p q w x _ (number G p q (sink G p q z.val.2)) at hi
    rw [live w y (.deliver z),live w x (.deliver z)] at hi
    exact hi

def uncoded (enc : (Fin n → Fin M) → Fin p → Fin (2^t))
    (e : Fin M ↪ (Fin q → Fin (2^t))) : DataMap n p q t M :=
  fun x l => match l with
    | ⟨none,k⟩ => enc x k
    | ⟨some i,k⟩ => e (x i) k

theorem from_coloring {C : Type} [Fintype C] {enc : (Fin n → Fin M) → C}
    (h : Separates G enc) (hM : 0 < M) (hm : M ≤ (2^t)^q)
    (hc : Fintype.card C ≤ (2^t)^p) : Exact (dag G p q) t M := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (Fin q → Fin (2^t)) by simpa using hm)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin p → Fin (2^t)) by simpa using hc)
  apply realize G p q (uncoded p q (fun x => b (enc x)) e) hM
  rintro ⟨(_|_),i⟩ x y hh
  · exact e.injective (funext fun k => hh (some i) rfl k)
  exact h i x y (b.injective (funext fun k => hh none trivial k))
    (fun j hj => e.injective (funext fun k => hh (some j) hj k))
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.decodable, ``Pipe.realize, ``Pipe.uncoded, ``Pipe.from_coloring] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
