import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Link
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

def fromY (seed : V) (trace : ℕ → Fin m → H) :=
  track (seed,fun i => (⟨0,S.lp i⟩ : Fin (S.l i))) (fun r w => (T r).cribY (u r,w)) trace

def fromX (seed : U) (trace : ℕ → Fin m → G) :=
  track (seed,fun i => (⟨0,S.kp i⟩ : Fin (S.k i))) (fun r w => (T r).cribX (w,v r)) trace

def transmitX (seed : V) (r : ℕ) (trace : ℕ → Fin m → H) :=
  let recvd := S.fromY T u seed trace
  (T r).tx (u r,(recvd r).1) (u (r+1)) (S.sendLeft x r (fun a => (recvd (a+1)).2)) (j r)

def transmitY (seed : U) (r : ℕ) (trace : ℕ → Fin m → G) :=
  let recvd := S.fromX T v seed trace
  (T r).ty ((recvd r).1,v r) (v (r+1)) (S.sendRight y r (fun a => (recvd (a+1)).2)) (k r)

theorem receiveY (h : Y → H) (r : ℕ) (good : ∀ i, i < r → S.bookY T x y u v k h i)
    (trace : ℕ → Fin m → H)
    (he : ∀ i, i < r → trace i = h ∘ S.idealY T x y u v k i) :
    S.fromY T u (v 0) trace r = (v r,if r = 0 then fun i => ⟨0,S.lp i⟩ else S.rightPacket x y (r-1)) := by
  unfold fromY
  refine track_correct _ _ (fun a => (v a,if a = 0 then fun i => ⟨0,S.lp i⟩ else S.rightPacket x y (a-1)))
    (fun i => h ∘ S.idealY T x y u v k i) rfl r ?_ trace he
  intro i hi
  simpa [bookY] using good i hi

theorem receiveX (g : X → G) (r : ℕ) (good : ∀ i, i < r → S.bookX T x y u v j g i)
    (trace : ℕ → Fin m → G)
    (he : ∀ i, i < r → trace i = g ∘ S.idealX T x y u v j i) :
    S.fromX T v (u 0) trace r = (u r,if r = 0 then fun i => ⟨0,S.kp i⟩ else S.leftPacket x y (r-1)) := by
  unfold fromX
  refine track_correct _ _ (fun a => (u a,if a = 0 then fun i => ⟨0,S.kp i⟩ else S.leftPacket x y (a-1)))
    (fun i => g ∘ S.idealX T x y u v j i) rfl r ?_ trace he
  intro i hi
  simpa [bookX] using good i hi
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.fromY, ``Sensing.fromX, ``Sensing.transmitX, ``Sensing.transmitY, ``Sensing.receiveY, ``Sensing.receiveX] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
