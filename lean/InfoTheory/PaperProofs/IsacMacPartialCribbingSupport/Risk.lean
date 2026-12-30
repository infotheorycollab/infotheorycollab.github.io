import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WordBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {M Y : Type} [Fintype Y] {n R : ℕ}

def fault (P : Prop) : ℝ := if P then 0 else 1

theorem fault_nonneg (P : Prop) : 0 ≤ fault P := by unfold fault; split <;> norm_num

theorem fault_sum (P : ℕ → Prop) (Q : Prop) (h : (∀ i, i < R → P i) → Q) :
    fault Q ≤ ∑ i ∈ range R, fault (P i) := by
  by_cases e : Q
  · simpa [fault,e] using sum_nonneg (s:=range R) (fun i _ => fault_nonneg (P i))
  · have hn := mt h e
    push Not at hn
    obtain ⟨i,hi,he⟩ := hn
    have hj := single_le_sum (f:=fun i => fault (P i)) (fun r _ => fault_nonneg (P r))
      (mem_range.mpr hi)
    simpa [fault,e,he] using hj

theorem penalty_le (P : ProbDist (Fin n → Y)) (f : (Fin n → Y) → M) (w : M)
    (Q : ℕ → (Fin n → Y) → Prop) (h : ∀ y, (∀ i, i < R → Q i y) → f y = w) :
    penalty P f w ≤ ∑ i ∈ range R, ∑ y, P.pmf y * fault (Q i y) := by
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg y)
  exact fault_sum (fun i => Q i y) (w = f y) (fun a => (h y a).symm)
end Decode
open Lean in
run_cmd do
  for n in #[``Decode.fault, ``Decode.fault_nonneg, ``Decode.fault_sum, ``Decode.penalty_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
