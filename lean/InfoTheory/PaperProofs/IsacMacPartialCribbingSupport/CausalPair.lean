import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DuplexWords
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Dialogue
namespace Xor

/-- A pair of feedback encoders after conditioning on the public
auxiliaries. Each action uses the private strategy, state and past
pairs. Allowing the full own state only enlarges the class. -/
structure CausalPair (n : ℕ) where
  M : Type
  N : Type
  K : Type
  J : Type
  [fm : Fintype M]
  [fn : Fintype N]
  [fk : Fintype K]
  [fj : Fintype J]
  [nk : Nonempty K]
  [nj : Nonempty J]
  p : ProbDist M
  q : ProbDist N
  f : M → K
  g : N → J
  a : List BitPair → Record K Bool n → Fin 2
  b : List BitPair → Record J Bool n → Fin 2
  r : ℕ
  s : ℕ
  v : List BitPair → Record M Bool n → Fin r
  w : List BitPair → Record N Bool n → Fin s

namespace CausalPair
attribute [instance] fm fn fk fj nk nj
variable {n : ℕ} (P : CausalPair n)

def duplex : Duplex (Record P.M Bool n) (Record P.N Bool n)
    (Record P.K Bool n) (Record P.J Bool n) :=
  ⟨Prod.map id P.f,Prod.map id P.g,P.a,P.b,P.r,P.s,P.v,P.w⟩

abbrev Guess₁ := Fin n → P.duplex.Out → Record P.M Bool n → Pair
abbrev Guess₂ := Fin n → P.duplex.Out → Record P.N Bool n → Pair

def frame (a : P.Guess₁) (b : P.Guess₂) : Frame n where
  M := P.M
  N := P.N
  L := P.duplex.Out
  m := P.p
  q := P.q
  u := Duplex.steps n
  len := Duplex.count n
  c := P.duplex.tree n []
  r := a
  s := b

variable {O Q : Type} [Fintype O] [Fintype Q]
  (a : P.Guess₁) (b : P.Guess₂)
  (v : Frame.Result P.N P.duplex.Out O n) (w : Frame.Result P.M P.duplex.Out Q n)

def project : Projection (P.frame a b) where
  K := P.K
  J := P.J
  O := O
  P := Q
  f := P.f
  g := P.g
  v := v
  w := w

theorem valid : (P.project a b v w).causal :=
  ⟨P.duplex.causal_left n,P.duplex.causal_right n⟩
end CausalPair
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.CausalPair.duplex, ``Xor.CausalPair.frame, ``Xor.CausalPair.project, ``Xor.CausalPair.valid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
