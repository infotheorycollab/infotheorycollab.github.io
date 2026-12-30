import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Execute
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Scatter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib Block
variable {A B D E X Y G H O U V J K M N : Type} {m t b n : ℕ}

structure Stream (M U J : Type) (b : ℕ) where
  seed : U
  fresh : M → ℕ → U
  privatePart : M → ℕ → J
  init : ∀ w, fresh w 0 = seed
  finish : ∀ w, fresh w (b+1) = seed
  recover : (Fin b → U × J) → M
  correct : ∀ w, recover (fun i => (fresh w (i.val+1),privatePart w i.val)) = w

namespace Sensing
variable [Fintype A] [Fintype B] (S : Sensing A B D E m t)
  (T : S.Books X Y G H O U V J K)
  (F : Stream M U J b) (L : Stream N V K b)
  (a : A) (c : B) (o : O)
  (st : (Fin n → A) × (Fin n → B)) (out : Fin n → O)

def rxStep (b : ℕ) :=
  S.decodeStep T (view (b:=b) a st.1) (view c st.2) (read a st.1) (read c st.2) (read o out)

def receiver :=
  let step := S.rxStep T a c o st out b
  let w (i : Fin b) := backward step (F.seed,L.seed) (i.val+1) (b-i.val)
  (F.recover (fun i => ((w i).1,(step i.val (w i)).2.1)),
   L.recover (fun i => ((w i).2,(step i.val (w i)).2.2)))

theorem receiver_ok (x : M) (y : N)
    (good : ∀ i, i ≤ b → S.rxStep (b:=b) T a c o st out i
      (F.fresh x (i+1),L.fresh y (i+1)) =
      ((F.fresh x i,L.fresh y i),F.privatePart x i,L.privatePart y i)) :
    S.receiver T F L a c o st out = (x,y) := by
  have he := S.decode_success T (view (b:=b) a st.1) (view c st.2)
    (F.fresh x) (L.fresh y) (F.privatePart x) (L.privatePart y)
    (read a st.1) (read c st.2) (read o out) (F.seed,L.seed)
    (by rw [F.finish,L.finish]) good
  refine Prod.ext (Eq.trans ?_ (F.correct x)) (Eq.trans ?_ (L.correct y))
  · dsimp only [receiver]
    apply congrArg F.recover
    funext i
    exact congrArg (fun e => (e.1.1,e.2.1)) (he i)
  · dsimp only [receiver]
    apply congrArg L.recover
    funext i
    exact congrArg (fun e => (e.1.2,e.2.2)) (he i)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.rxStep, ``Sensing.receiver, ``Sensing.receiver_ok] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
