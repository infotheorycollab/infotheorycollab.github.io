import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FalseScore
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
  (l : L) (r : R) (w : Candidates I J K)
  (a : Fin m → A) (b : Fin m → B)

structure Tests where
  left : ℝ
  right : ℝ
  x : ℝ
  y : ℝ
  both : ℝ
  all : ℝ

variable (t : Tests)

def decide (fallback : Candidates I J K) :=
  ballot fallback
    (fun v => score U l r v a b (privateMetric C U C.first) t.x)
    (fun v => score U l r v a b (privateMetric C U C.second) t.y)
    (fun v => score U l r v a b (privateMetric C U C.tag) t.both)
    (fun v => score U l r v a b (fullMetric C U) t.all)

def fee (c : ℕ) (d : ℝ) (m : ℕ) := toll c (1 / (2:ℝ)^((m:ℝ)*d))

def price (c : ℕ) (f : A → B → Fin U.n × X × Y → O → ℝ) (d : ℝ) :=
  conditionalMiss (input U) (fun u v z => C.W u v z.2) f d a b + fee c d m

def charges (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :=
  price C U a b (Fintype.card J) (privateMetric C U C.first) t.x +
    (price C U a b (Fintype.card K) (privateMetric C U C.second) t.y +
    (price C U a b (Fintype.card (J × K)) (privateMetric C U C.tag) t.both +
    price C U a b (Fintype.card (Candidates I J K)) (fullMetric C U) t.all))

theorem decision_risk (fallback : Candidates I J K) :
    riskOf (sample C U l r w a b)
      (fun s => decide C U l r a b t fallback s = w) ≤ charges C U a b t I J K := by
  let P := sample C U l r w a b
  refine le_trans (ballot_risk P fallback w
    (fun v => score U l r v a b (privateMetric C U C.first) t.x)
    (fun v => score U l r v a b (privateMetric C U C.second) t.y)
    (fun v => score U l r v a b (privateMetric C U C.tag) t.both)
    (fun v => score U l r v a b (fullMetric C U) t.all)
    (1 / (2:ℝ)^((m:ℝ)*t.x)) (1 / (2:ℝ)^((m:ℝ)*t.y))
    (1 / (2:ℝ)^((m:ℝ)*t.both)) (1 / (2:ℝ)^((m:ℝ)*t.all))
    (by positivity) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ (fun v hv => full_le C U l r w a b v hv t.all)) ?_
  · intro j hj
    apply private_le
    intro u v
    rw [private_eq]
    simp [Ne.symm hj,Channel.first,Channel.tag,both]
  · intro k hk
    apply private_le
    intro u v
    rw [private_eq]
    simp [Ne.symm hk,Channel.second,Channel.tag,both]
  · intro j k hj hk
    apply private_le
    intro u v
    rw [private_eq]
    simp [Ne.symm hj,Ne.symm hk,Channel.tag,both]
  · simp only [P,true_score,charges,price,fee,le_refl]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.decide, ``Packing.fee, ``Packing.price, ``Packing.charges, ``Packing.decision_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
