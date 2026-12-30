import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TailBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Decode
open scoped Classical
namespace Packing
variable {m : ℕ} {A : Type} [Fintype A]

def accepts (r : ℝ) (v : Fin m → ℝ) := (2:ℝ)^((m:ℝ)*r) ≤ ∏ i, v i

theorem accepted {r : ℝ} (v : Fin m → ℝ) (hv : ∀ i, 0 < v i)
    (h : (m:ℝ)*r ≤ ∑ i, log2 (v i)) : accepts r v := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h).trans_eq ?_
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),log2,
    mul_comm (Real.log 2),div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',Real.exp_log (hv i)]

theorem false_alarm (P : Fin m → ProbDist A) (f : Fin m → A → ℝ)
    (hf : ∀ i a, 0 ≤ f i a) (h : ∀ i, mean (P i) (f i) ≤ 1) (r : ℝ) :
    mean (piProdDist P) (fun x => fault (¬ accepts r (fun i => f i (x i)))) ≤
      1 / (2:ℝ)^((m:ℝ)*r) := by
  rw [le_div_iff₀ (by positivity),mean,sum_mul]
  calc
    _ ≤ ∑ x : Fin m → A, ∏ i, (P i).pmf (x i) * f i (x i) := by
      apply sum_le_sum
      intro x _
      rw [prod_mul_distrib,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ((piProdDist P).nonneg x)
      unfold fault
      split
      · rw [zero_mul]
        exact prod_nonneg (fun i _ => hf _ _)
      · rename_i hn
        rw [one_mul]
        exact not_not.mp hn
    _ ≤ 1 := by
      rw [← Fintype.prod_sum (fun i a => (P i).pmf a * f i a)]
      exact prod_le_one₀ (fun i _ => sum_nonneg fun a _ =>
        mul_nonneg ((P i).nonneg a) (hf i a)) (fun i _ => h i)
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.accepts, ``Packing.accepted, ``Packing.false_alarm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
