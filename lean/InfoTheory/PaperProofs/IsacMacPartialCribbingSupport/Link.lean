import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Backward
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PackLocal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

/-- One random-coding realization. The receiver knows the ideal sensing
indices and the fresh common pair when performing its backward test. -/
structure Link (A B X Y G H O U V J K L R : Type) (m : ℕ) where
  tx : U × V → U → L → J → Fin m → X
  ty : U × V → V → R → K → Fin m → Y
  cribX : U × V → (Fin m → G) → U × L
  cribY : U × V → (Fin m → H) → V × R
  test : U × V → L → R → (Fin m → A) → (Fin m → B) → (Fin m → O) → (U × V) × J × K

namespace Sensing
variable (S : Sensing A B D E m t)
abbrev Books (X Y G H O U V J K : Type) :=
  ℕ → Link A B X Y G H O U V J K S.Left S.Right m

variable (T : S.Books X Y G H O U V J K)
  (x : Fin b → Fin m → A) (y : Fin b → Fin m → B)
  (u : ℕ → U) (v : ℕ → V) (j : ℕ → J) (k : ℕ → K)

/-- u 0 and v 0 are fixed. The common indices for source block i are
u (i+1), v (i+1). They become cloud indices in the next block. -/
def idealX (r : ℕ) := (T r).tx (u r,v r) (u (r+1)) (S.leftPacket x y r) (j r)
def idealY (r : ℕ) := (T r).ty (u r,v r) (v (r+1)) (S.rightPacket x y r) (k r)

def bookX (g : X → G) (r : ℕ) :=
  (T r).cribX (u r,v r) (g ∘ S.idealX T x y u v j r) = (u (r+1),S.leftPacket x y r)

def bookY (h : Y → H) (r : ℕ) :=
  (T r).cribY (u r,v r) (h ∘ S.idealY T x y u v k r) = (v (r+1),S.rightPacket x y r)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.idealX, ``Sensing.idealY, ``Sensing.bookX, ``Sensing.bookY] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
