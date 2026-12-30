import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProductLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge
namespace Decode
variable {Y : Type} [Fintype Y] {n : ℕ} (P Q : Fin n → ProbDist Y)

theorem log_word {y : Fin n → Y} (hy : 0 < (piProdDist P).pmf y) :
    log2 ((piProdDist P).pmf y) = ∑ i, log2 ((P i).pmf (y i)) := by
  unfold log2
  rw [← sum_div]
  exact congrArg (· / Real.log 2) (Real.log_prod (fun i (_ : i ∈ univ) => (supported_letter P hy i).ne'))

theorem product_log (h : ∀ i, AbsCont (P i) (Q i)) :
    ∑ y, (piProdDist P).pmf y * log2 ((piProdDist P).pmf y / (piProdDist Q).pmf y) =
      ∑ i, ∑ a, (P i).pmf a * log2 ((P i).pmf a / (Q i).pmf a) := by
  have H (i : Fin n) := symbol_mean P i (fun a => log2 ((P i).pmf a / (Q i).pmf a))
  simp_rw [← H]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i y => (piProdDist P).pmf y *
    log2 ((P i).pmf (y i) / (Q i).pmf (y i)))]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  rcases ((piProdDist P).nonneg y).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  have hq := supported_word P Q h he
  have div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : log2 (a/b) = log2 a - log2 b := by
    rw [log2,Real.log_div ha.ne' hb.ne',sub_div];rfl
  rw [div _ _ he hq,log_word P he,log_word Q hq,← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun i _ =>
    (div _ _ (supported_letter P he i) (supported_letter Q hq i)).symm)
end Decode
open Lean in
run_cmd do
  for n in #[``Decode.log_word, ``Decode.product_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
