import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Transmit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

namespace Sensing
variable [Fintype A] [Fintype B]
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (x : Fin b → Fin m → A) (y : Fin b → Fin m → B)
  (u : ℕ → U) (v : ℕ → V) (j : ℕ → J) (k : ℕ → K)

theorem execute (g : X → G) (h : Y → H) (n : ℕ)
    (hx : ∀ i, i < n → S.bookX T x y u v j g i)
    (hy : ∀ i, i < n → S.bookY T x y u v k h i)
    (a : ℕ → Fin m → X) (c : ℕ → Fin m → Y)
    (ha : ∀ i, i < n → a i = S.transmitX T x u j (v 0) i (fun r => h ∘ c r))
    (hc : ∀ i, i < n → c i = S.transmitY T y v k (u 0) i (fun r => g ∘ a r)) :
    ∀ i, i < n → a i = S.idealX T x y u v j i ∧ c i = S.idealY T x y u v k i := by
  refine forward (n:=n) (S.transmitX T x u j (v 0)) (S.transmitY T y v k (u 0))
    (fun w => g ∘ w) (fun w => h ∘ w) a c _ _ ha hc ?_ ?_
  · exact fun r hr => S.correctX T x y u v j k h r (fun i hi => hy i (hi.trans hr))
  · exact fun r hr => S.correctY T x y u v j k g r (fun i hi => hx i (hi.trans hr))

def decodeStep (a : ℕ → Fin m → A) (c : ℕ → Fin m → B) (out : ℕ → Fin m → O)
    (r : ℕ) (w : U × V) :=
  (T r).test w (S.leftPacket x y r) (S.rightPacket x y r) (a r) (c r) (out r)

theorem decode_success (a : ℕ → Fin m → A) (c : ℕ → Fin m → B) (out : ℕ → Fin m → O)
    (seed : U × V) (hs : seed = (u (b+1),v (b+1)))
    (good : ∀ i, i ≤ b → S.decodeStep T x y a c out i (u (i+1),v (i+1)) =
      ((u i,v i),j i,k i)) (i : Fin b) :
    let step := S.decodeStep T x y a c out
    let w := backward step seed (i.val+1) (b-i.val)
    (w,(step i.val w).2) = ((u (i.val+1),v (i.val+1)),j i.val,k i.val) :=
  decoded (S.decodeStep T x y a c out) (fun r => (u r,v r)) (fun r => (j r,k r)) b seed hs good i
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.execute, ``Sensing.decodeStep, ``Sensing.decode_success] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
