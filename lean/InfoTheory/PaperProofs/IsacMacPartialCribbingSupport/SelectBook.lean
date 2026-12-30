import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Schedule
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Select
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
open Filter Topology
variable {z x : Point} {r s η : ℝ} {t : Tests} {k : ℕ}

variable {M N P Q : Type} [Fintype M] [Fintype N] [Fintype P] [Fintype Q]
  [Nonempty M] [Nonempty N] [Nonempty O] {b n : ℕ} [NeZero m] [NeZero n]

set_option synthInstance.maxSize 4096 in
theorem selectBook (S : Sensing A B D E m k) (F : Stream M P J b) (W : Stream N Q K b)
    (a : A) (c : B) (j : J) (i : K) (R : ℕ) (hr : R*m ≤ n)
    (h : bound C U t (Fintype.card (P × S.Left)) (Fintype.card (Q × S.Right))
      (Fintype.card J) (Fintype.card K) (Fintype.card (Candidates (P × Q) J K)) m ≤ η) :
    ∃ T : S.Books X Y G H O P Q J K, S.budget T F W C a c R n ≤ R*η := by
  let l : S.Left := fun u => ⟨0,S.kp u⟩
  let r : S.Right := fun u => ⟨0,S.lp u⟩
  have he := random_book C U t (F.seed,W.seed) l r j i m
  obtain ⟨T,hT⟩ := S.derandomize F W C a c _ _ R hr _ he
  exact ⟨T,hT.trans (mul_le_mul_of_nonneg_left h (by positivity))⟩
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.selectBook] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
