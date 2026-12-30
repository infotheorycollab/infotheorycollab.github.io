import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyDebit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Record
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Split
variable {a : ProbDist A} (s : Split a)

theorem no_debit (he : shannonEntropy a = ∑ i, s.w.pmf i * shannonEntropy (s.row i))
    (x : A) : negMulLog (a.pmf x) = ∑ i, s.w.pmf i * negMulLog ((s.row i).pmf x) := by
  simp only [Known.shannonEntropy_eq_sum_negMulLog,← mul_div_assoc,← sum_div] at he
  have h := (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp he
  simp_rw [mul_sum] at h
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i y =>
    s.w.pmf i * negMulLog ((s.row i).pmf y))] at h
  have le (y : A) : ∑ i, s.w.pmf i * negMulLog ((s.row i).pmf y) ≤ negMulLog (a.pmf y) := by
    simpa only [smul_eq_mul,s.mean] using Real.concaveOn_negMulLog.le_map_sum
      (fun i _ => s.w.nonneg i) s.w.sum_one (fun i _ => (s.row i).nonneg y)
  exact ((sum_eq_sum_iff_of_le (fun y _ => le y)).mp h.symm x (mem_univ _)).symm

theorem silent (he : shannonEntropy a = ∑ i, s.w.pmf i * shannonEntropy (s.row i))
    {j : Fin s.n} (hj : 0 < s.w.pmf j) : s.row j = a := by
  apply Known.Operational.probDist_eq_of_pmf
  intro x
  have iff := Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_nonneg
    (fun i _ => s.w.nonneg i) s.w.sum_one (fun i _ => (s.row i).nonneg x)
  have eq := iff.mp (by simpa only [smul_eq_mul,s.mean] using s.no_debit he x)
  calc
    _ = ∑ i, s.w.pmf i * (s.row j).pmf x := by rw [← sum_mul,s.w.sum_one,one_mul]
    _ = ∑ i, s.w.pmf i * (s.row i).pmf x := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : s.w.pmf i = 0
      · rw [h,zero_mul,zero_mul]
      rw [eq (mem_univ j) hj.ne' hi h]
    _ = _ := s.mean x
end Split
open Lean in
run_cmd do
  for n in #[``Split.no_debit, ``Split.silent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
