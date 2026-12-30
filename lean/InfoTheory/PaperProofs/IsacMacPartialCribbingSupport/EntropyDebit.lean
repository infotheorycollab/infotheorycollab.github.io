import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import InfoTheory.Bridge.Quantum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

theorem split_debit {a : ProbDist A} (s : Split a) :
    ∑ i, s.w.pmf i * shannonEntropy (s.row i) ≤ shannonEntropy a := by
  simp only [shannonEntropy,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h := Bridge.concaveOn_negPLogP.le_map_sum
    (fun i _ => s.w.nonneg i) s.w.sum_one (fun i _ => (s.row i).nonneg x)
  simpa only [smul_eq_mul,s.mean] using h

theorem mix_budget {n : ℕ} (w : ProbDist (Fin n)) {z : Fin n → Point} {r t : ℝ}
    (h : ∀ i, (z i).1 ≤ r ∧ (z i).2.1 ≤ t) :
    (mix w z).1 ≤ r ∧ (mix w z).2.1 ≤ t := by
  simp only [mix,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (w.nonneg i)).trans_eq
      (by rw [← sum_mul,w.sum_one,one_mul])
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (w.nonneg i)).trans_eq
      (by rw [← sum_mul,w.sum_one,one_mul])

theorem turns_budget {z : Point} {l : List Bool} {a : ProbDist A} {b : ProbDist B}
    {d : A → B → D → ℝ} {e : B → A → E → ℝ} (h : Turns d e l a b z) :
    z.1 ≤ shannonEntropy a ∧ z.2.1 ≤ shannonEntropy b := by
  induction h with
  | leaf => exact ⟨le_rfl,le_rfl⟩
  | left s k ih =>
    simp only [mix,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    constructor
    · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).1 (s.w.nonneg i)).trans
        (split_debit s)
    · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).2 (s.w.nonneg i)).trans_eq
        (by rw [← sum_mul,s.w.sum_one,one_mul])
  | right s k ih =>
    simp only [mix,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    constructor
    · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).1 (s.w.nonneg i)).trans_eq
        (by rw [← sum_mul,s.w.sum_one,one_mul])
    · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).2 (s.w.nonneg i)).trans
        (split_debit s)

theorem protocol_budget {z : Point} {t : ℕ} {a : ProbDist A} {b : ProbDist B}
    {d : A → B → D → ℝ} {e : B → A → E → ℝ} (h : protocol d e t a b z) :
    z.1 ≤ shannonEntropy a ∧ z.2.1 ≤ shannonEntropy b := by
  obtain ⟨_,w,g,ht,rfl⟩ := h
  apply mix_budget
  intro i
  obtain ⟨_,_,hi⟩ := ht i
  exact turns_budget hi
open Lean in
run_cmd do
  for n in #[``split_debit, ``mix_budget, ``turns_budget, ``protocol_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
