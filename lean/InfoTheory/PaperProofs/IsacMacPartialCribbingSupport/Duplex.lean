import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CommonCharge
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Policy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Dialogue
namespace Xor
abbrev BitPair := Fin 2 × Fin 2

/-- A simultaneous binary transmission each round followed by two
simultaneous finite descriptions. The keys retain the state and
strategy but discard any private compression randomness. -/
structure Duplex (X Y K J : Type) where
  f : X → K
  g : Y → J
  a : List BitPair → K → Fin 2
  b : List BitPair → J → Fin 2
  r : ℕ
  s : ℕ
  v : List BitPair → X → Fin r
  w : List BitPair → Y → Fin s

namespace Duplex
variable {X Y K J : Type} (D : Duplex X Y K J)
abbrev Out := List BitPair × Fin D.r × Fin D.s

def steps : ℕ → List Bool
  | 0 => [false,true]
  | n+1 => false :: true :: steps n

theorem count (n : ℕ) : (steps n).length = 2*n+2 := by
  induction n <;> simp_all [steps] <;> omega

def tree : (n : ℕ) → List BitPair → Dialogue X Y D.Out (steps n)
  | 0,h => .left (D.v h) fun i => .right (D.w h) fun j => .endAt (h,i,j)
  | n+1,h => .left (D.a h ∘ D.f) fun i => .right (D.b h ∘ D.g) fun j =>
    tree n ((i,j)::h)

def flow (k : K) (j : J) : ℕ → List BitPair → List BitPair
  | 0,_ => []
  | n+1,h => let z := (D.a h k,D.b h j)
             z :: flow k j n (z::h)

theorem size (k : K) (j : J) (n : ℕ) (h : List BitPair) :
    (D.flow k j n h).length = n := by
  induction n generalizing h <;> simp_all [flow]

theorem transcript (x : X) (y : Y) (n : ℕ) (h : List BitPair) :
    let t := (D.flow (D.f x) (D.g y) n h).reverse ++ h
    (D.tree n h).label x y = (t,D.v t x,D.w t y) := by
  induction n generalizing h <;> simp_all [flow,tree,label]
end Duplex
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.Duplex.steps, ``Xor.Duplex.count, ``Xor.Duplex.tree, ``Xor.Duplex.flow, ``Xor.Duplex.size, ``Xor.Duplex.transcript] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
