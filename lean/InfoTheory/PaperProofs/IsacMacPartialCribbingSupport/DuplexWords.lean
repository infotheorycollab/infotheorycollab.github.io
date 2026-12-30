import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Duplex
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Dialogue
namespace Xor.Duplex
variable {X Y K J : Type} (D : Duplex X Y K J)

theorem sent_left (x : X) (y : Y) (n : ℕ) (h : List BitPair) :
    let z := D.flow (D.f x) (D.g y) n h
    (D.tree n h).sent x y = z.map (fun t => t.1.val) ++ [(D.v (z.reverse ++ h) x).val] := by
  induction n generalizing h <;> simp_all [tree,sent,flow]

theorem sent_right (x : X) (y : Y) (n : ℕ) (h : List BitPair) :
    let z := D.flow (D.f x) (D.g y) n h
    (D.tree n h).mirror.sent y x = z.map (fun t => t.2.val) ++ [(D.w (z.reverse ++ h) y).val] := by
  induction n generalizing h <;> simp_all [tree,mirror,sent,flow]

theorem causal_left (n : ℕ) : (D.tree n []).causalPrefix D.f := by
  intro x z y e
  simp [physical,D.sent_left,e]

theorem causal_right (n : ℕ) : (D.tree n []).mirror.causalPrefix D.g := by
  intro y z x e
  simp [physical,D.sent_right,e]
end Xor.Duplex
open Lean in
run_cmd do
  for n in #[``Xor.Duplex.sent_left, ``Xor.Duplex.sent_right, ``Xor.Duplex.causal_left, ``Xor.Duplex.causal_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
