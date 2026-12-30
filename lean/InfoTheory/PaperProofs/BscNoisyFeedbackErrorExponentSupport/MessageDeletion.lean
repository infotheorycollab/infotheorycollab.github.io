import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ConverseLimit

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter Topology

variable {m n : ℕ} {p q : ℝ}

theorem noisyMin_le_code (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    noisyMinError p q n m ≤ noisyAvgError p q enc dec := by
  classical
  let F := fun z : FeedbackEncoder m n × Decoder m n => noisyAvgError p q z.1 z.2
  unfold noisyMinError
  refine csInf_le ?_ ⟨enc,dec,rfl⟩
  apply (Set.finite_range F).bddBelow.mono
  rintro _ ⟨a,b,rfl⟩
  exact ⟨(a,b),rfl⟩

theorem delete_worst (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hm : 0 < m) :
    noisyMinError p q n m ≤ noisyMinError p q n (m+1) := by
  classical
  obtain ⟨enc,dec,h⟩ := noisy_attained (n := n) (m := m+1) (by omega) p q
  let e := messageError p q enc dec
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let enc' : FeedbackEncoder m n := fun t j => enc t (i.succAbove j)
  let dec' : Decoder m n := fun y => Function.invFun i.succAbove (dec y)
  have hd (j : Fin m) : messageError p q enc' dec' j ≤ e (i.succAbove j) := by
    unfold e
    rw [← observed_error, ← observed_error]
    refine Finset.sum_le_sum fun x _ => ?_
    have hn : 0 ≤ path (observed p q enc (i.succAbove j)) x :=
      Finset.prod_nonneg fun t _ => (trueStep_pos hp hq _ _).le
    by_cases hy : dec (Prod.fst ∘ x) = i.succAbove j
    · have he : dec' (Prod.fst ∘ x) = j := by
        unfold dec'
        rw [hy,Function.leftInverse_invFun i.succAbove_right_injective]
      simp [he,hy]
    · rw [ite_eq_left hy]
      split
      · exact le_rfl
      · exact hn
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ => hi (i.succAbove j) (Finset.mem_univ _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [h]
  refine (noisyMin_le_code enc' dec').trans ?_
  change 1/(m:ℝ) * (∑ j, messageError p q enc' dec' j) ≤ 1/(↑(m+1 : ℕ):ℝ) * ∑ j, e j
  rw [Fin.sum_univ_succAbove e i, one_div, one_div, ← div_eq_inv_mul, ← div_eq_inv_mul]
  have h₀ : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ h₀ (by positivity)]
  push_cast
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd j)
  linarith only [hb, mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ m+1 by positivity)]

theorem noisy_message_mono (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {l : ℕ} (hm : 0 < m) (h : m ≤ l) :
    noisyMinError p q n m ≤ noisyMinError p q n l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih => exact ih.trans (delete_worst hp hq (by omega))

/-- Choose the all-false output and echo histories and one message that
the decoder misses. This provides a uniform exponential lower bound. -/
theorem noisy_error_lower (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) (hm : 2 ≤ m) :
    1/2 * (p*q)^n ≤ noisyMinError p q n m := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1, by linarith [hq.2]⟩
  refine le_trans ?_ (noisy_message_mono hp' hq' (by norm_num) hm)
  obtain ⟨enc,dec,he⟩ := noisy_attained (m := 2) (n := n) (by norm_num) p q
  rw [he]
  let x : Fin n → Obs := fun _ => (false,false)
  obtain ⟨i,hi⟩ := exists_ne (dec (Prod.fst ∘ x))
  change 1/2 * (p*q)^n ≤ 1/(↑(2:ℕ):ℝ) * ∑ j, messageError p q enc dec j
  push_cast
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ i))) (by norm_num)
  · rw [← observed_error]
    refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ x))
    · rw [ite_eq_left (Ne.symm hi)]
      have h₁ : (p*q)^n = ∏ _ : Fin n, p*q := by simp
      rw [h₁]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hp.1.le hq.1.le) ?_
      intro t _
      unfold observed trueStep
      exact mul_le_mul (by split <;> linarith [hp.2]) (by split <;> linarith [hq.2])
        hq.1.le (by split <;> linarith [hp.1,hp.2])
    · intro y _
      split
      · exact Finset.prod_nonneg fun t _ => (trueStep_pos hp' hq' _ _).le
      · exact le_rfl
  · intro j _
    rw [← observed_error]
    apply Finset.sum_nonneg
    intro y _
    split
    · exact Finset.prod_nonneg fun t _ => (trueStep_pos hp' hq' _ _).le
    · exact le_rfl

theorem upperExponent_antitone (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (M N : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n) (hMN : ∀ᶠ n in atTop, M n ≤ N n) :
    upperExponent p q N ≤ upperExponent p q M := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hpos (k : ℕ) : (0 : ℝ) < 1/2 * (p*q)^k :=
    mul_pos (by norm_num) (pow_pos (mul_pos hp.1 hq.1) _)
  apply limsup_le_limsup
  · filter_upwards [hM,hMN] with n hn hmn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (Real.log_le_log ((hpos n).trans_le (noisy_error_lower hp hq hn))
      (noisy_message_mono hp' hq' (by omega) hmn))
  · apply IsCoboundedUnder.of_frequently_ge (a := (0:ℝ))
    apply Eventually.frequently
    filter_upwards [hM,hMN] with n hn hmn
    have h := noisy_error_unit (n := n) (m := N n) (by omega) hp' hq'
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h.1 h.2)) (by positivity)
  · refine ⟨Real.log 2 - Real.log (p*q), ?_⟩
    change ∀ᶠ n in atTop, -Real.log (noisyMinError p q n (M n)) / n ≤ Real.log 2 - Real.log (p*q)
    filter_upwards [hM,eventually_ge_atTop 1] with n hn hn'
    have h := Real.log_le_log (hpos n) (noisy_error_lower hp hq hn)
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (mul_pos hp.1 hq.1).ne'),
      Real.log_pow,one_div, Real.log_inv] at h
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
    change -Real.log (noisyMinError p q n (M n)) / n ≤ _
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [h, mul_le_mul_of_nonneg_right h₁ (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

open Lean Elab Command in
run_cmd do
  for result in #[``noisy_message_mono, ``noisy_error_lower, ``upperExponent_antitone] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
