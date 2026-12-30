import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MessageDeletion
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoIgnoring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Real Filter
noncomputable section

variable {m n : ℕ} {p q : ℝ}

theorem fair_path_bound (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Obs) :
    (2*q)^n * path (observed p (1/2) enc i) y ≤ path (observed p q enc i) y := by
  rw [show (2*q)^n = ∏ _ : Fin n, 2*q by simp]
  unfold path
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun t _ => mul_nonneg (by linarith [hq.1]) (trueStep_pos
      ⟨hp.1,by linarith [hp.2]⟩ ⟨by norm_num,by norm_num⟩ _ _).le
  · intro t _
    unfold observed trueStep
    split_ifs <;> nlinarith [hp.1,hp.2,hq.1,hq.2]

theorem fair_comparison (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hm : 2 ≤ m) :
    (2*q)^n * noisyMinError p (1/2) n m ≤ noisyMinError p q n m ∧
    noisyMinError p q n m ≤ noisyMinError p (1/2) n m := by
  have hm' : 0 < m := by omega
  constructor
  · obtain ⟨enc,dec,he⟩ := noisy_attained (n := n) hm' p q
    rw [he]
    have hh := noisyMin_le_code (p := p) (q := 1/2) enc dec
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (by linarith [hq.1]) _)).trans ?_
    change (2*q)^n * (1/(m:ℝ) * ∑ i, messageError p (1/2) enc dec i) ≤
      1/(m:ℝ) * ∑ i, messageError p q enc dec i
    rw [mul_left_comm,Finset.mul_sum ((Finset.univ : Finset (Fin m))) _ ((2*q)^n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← observed_error,← observed_error, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · exact fair_path_bound hp hq enc i y
    · simp
  · have hp' : p ≤ 1 := by linarith [hp.2]
    rw [noisyMinError_half hm' hp.1.le hp']
    exact noisyMinError_le_nonfeedback hm' hp.1.le hp' hq.1.le (by linarith [hq.2])

def blockExponent (p q : ℝ) (n m : ℕ) := -log (noisyMinError p q n m) / n

theorem block_bounds (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hn : 0 < n) (hm : 2 ≤ m) :
    0 ≤ blockExponent p (1/2) n m ∧
    blockExponent p (1/2) n m ≤ blockExponent p q n m ∧
    blockExponent p q n m ≤ log 2 - log (p*q) ∧
    blockExponent p q n m ≤ blockExponent p (1/2) n m + -log (2*q) := by
  obtain ⟨hl,hu⟩ := fair_comparison (n := n) hp hq hm
  have hx := noisy_error_lower (n := n) hp hq hm
  have hy : 0 < (1:ℝ)/2*(p*q)^n := mul_pos (by norm_num) (pow_pos (mul_pos hp.1 hq.1) _)
  have he := hy.trans_le hx
  have ht := he.trans_le hu
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith
  unfold blockExponent
  refine ⟨?_,div_le_div_of_nonneg_right (neg_le_neg (log_le_log he hu)) hn'.le,?_,?_⟩
  · have h := noisy_error_unit (n := n) (m := m) (p := p) (q := 1/2) (by omega)
      ⟨hp.1,by linarith [hp.2]⟩ ⟨by norm_num,by norm_num⟩
    exact div_nonneg (neg_nonneg.mpr (log_nonpos ht.le h.2)) hn'.le
  · have h := log_le_log hy hx
    rw [log_mul (by norm_num) (pow_ne_zero _ (mul_pos hp.1 hq.1).ne'),
      log_pow, one_div, log_inv] at h
    rw [div_le_iff₀ hn']
    linarith only [h,mul_le_mul_of_nonneg_right h₁ (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  · have h₀ : 0 < 2*q := by linarith [hq.1]
    have h := log_le_log (mul_pos (pow_pos h₀ _) ht) hl
    rw [log_mul (pow_ne_zero _ h₀.ne') ht.ne',log_pow] at h
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``block_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "block_bounds depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
