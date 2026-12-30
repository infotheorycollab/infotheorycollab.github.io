import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedConverse

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport Real Filter
noncomputable section

/-- A uniform positive path, including q = 0. -/
theorem positive_error_path {p q : ℝ} {n m : ℕ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hm : 2 ≤ m) :
    1/(m:ℝ) * (p/2)^n ≤ noisyMinError p q n m := by
  have hm' : 0 < m := by omega
  obtain ⟨enc,dec,he⟩ := noisy_attained (m:=m) (n:=n) hm' p q
  rw [he]
  let x : Fin n → Obs := fun _ => (false,false)
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨i,hi⟩ := exists_ne (dec (Prod.fst ∘ x))
  have hpos (j : Fin m) (y : Fin n → Obs) :
      0 ≤ if dec (Prod.fst ∘ y) ≠ j then path (observed p q enc j) y else 0 := by
    split
    · apply Finset.prod_nonneg
      intro t _
      unfold observed trueStep
      split_ifs <;> exact mul_nonneg (by linarith [hp.1,hp.2]) (by linarith [hq.1,hq.2])
    · exact le_rfl
  change 1/(m:ℝ) * (p/2)^n ≤ 1/(m:ℝ) * ∑ j, messageError p q enc dec j
  simp_rw [← observed_error]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum
    (fun j _ => Finset.sum_nonneg (fun y _ => hpos j y)) (Finset.mem_univ i))) (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (fun y _ => hpos i y) (Finset.mem_univ x))
  rw [ite_eq_left hi.symm,show (p/2)^n = ∏ _ : Fin n, p/2 by simp [div_pow]]
  refine Finset.prod_le_prod₀ (fun _ _ => by have := hp.1; positivity) ?_
  intro t _
  unfold observed trueStep
  simp only [x,↓reduceIte]
  rw [div_eq_mul_one_div]
  exact mul_le_mul (by split <;> linarith [hp.2]) (by linarith [hq.2]) (by norm_num)
    (by split <;> linarith [hp.1,hp.2])

theorem rate_count {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    2 ≤ rateMessages R n ∧ (rateMessages R n:ℝ) ≤ 2*exp (n*R) := by
  have h : 1 < exp (n*R) := one_lt_exp_iff.mpr (by positivity)
  unfold rateMessages
  exact ⟨by exact_mod_cast (show (1:ℝ) < ⌈exp (n*R)⌉₊ from h.trans_le (Nat.le_ceil _)),
    by linarith [Nat.ceil_lt_add_one (exp_pos (n*R)).le]⟩

theorem block_upper {R p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    blockExponent p q n (rateMessages R n) ≤ log 2 + R - log (p/2) := by
  obtain ⟨hm,hc⟩ := rate_count hR hn
  have hM : 0 < (rateMessages R n:ℝ) := by exact_mod_cast (show 0 < rateMessages R n by omega)
  have h := hp.1
  have hl := log_le_log (by positivity) (positive_error_path (n:=n) hp hq hm)
  rw [log_mul (by positivity) (by positivity),one_div,log_inv,log_pow] at hl
  have hc' := log_le_log hM hc
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hc'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold blockExponent
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl,hc',mul_le_mul_of_nonneg_right hn' (log_nonneg (show (1:ℝ)≤2 by norm_num))]

theorem achieve_limit {R p q C E : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (hR : 0 < R) (hc : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, noisyMinError p q n (rateMessages R n) ≤ C*exp (-(n:ℝ)*E)) :
    E ≤ liminf (fun n => blockExponent p q n (rateMessages R n)) atTop := by
  have hb := isBoundedUnder_of_eventually_le (a:=log 2 + R - log (p/2))
    (u:=fun n => blockExponent p q n (rateMessages R n)) (f:=atTop)
    ((eventually_gt_atTop 0).mono fun _ hn => block_upper hp hq hR hn)
  by_contra! hh
  obtain ⟨D,hL,hD⟩ := exists_between hh
  apply hL.not_ge
  refine le_liminf_of_le hb.isCoboundedUnder_ge ?_
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hD)
  filter_upwards [h,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (log C))] with n he hn hd
  have hm := (rate_count hR hn).1
  have hM : 0 < (rateMessages R n:ℝ) := by exact_mod_cast (show 0 < rateMessages R n by omega)
  have hp' := hp.1
  have hl := log_le_log (lt_of_lt_of_le (by positivity) (positive_error_path hp hq hm)) he
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp] at hl
  unfold blockExponent
  rw [le_div_iff₀ (by positivity)]
  linarith only [hl,show log C ≤ n*(E-D) from hd]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``achieve_limit
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "achieve_limit depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
