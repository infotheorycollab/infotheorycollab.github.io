import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ResidualList
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellTail

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M m : ℕ} {p q t ε : ℝ}

def traceMask (E : FeedbackEncoder M m) (i : Fin M) (z : Trace m) : Word m :=
  fun k => decide ((z k).1 ≠ E k i (Prod.snd ∘ history z k))

def traceFeedback (q : ℝ) (z : Trace m) :=
  ∏ k, if (z k).2 = (z k).1 then 1-q else q

def referencePath (q : ℝ) (z : Trace m) := ∏ k,
  (1/2:ℝ)*(if (z k).2 = (z k).1 then 1-q else q)

def likelihoodBudget (t p ε : ℝ) :=
  bernCost t p + ε*|log (t/(1-t))-log (p/(1-p))|

theorem trace_row (p q : ℝ) (E : FeedbackEncoder M m) (i : Fin M) (z : Trace m) :
    path (observed p q E i) z = rowProduct (1-p) p (traceMask E i z)*traceFeedback q z := by
  rw [path,rowProduct,traceFeedback,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp [observed,trueStep,traceMask]

theorem trace_fair (q : ℝ) (E : FeedbackEncoder M m) (i : Fin M) (z : Trace m) :
    path (observed (1/2) q E i) z = referencePath q z := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [observed,trueStep,show (1:ℝ)-1/2 = 1/2 by norm_num,ite_self]

theorem reference_mass (q : ℝ) (m : ℕ) : ∑ z : Trace m, referencePath q z = 1 := by
  let E : FeedbackEncoder 1 m := fun _ _ _ => false
  simpa only [trace_fair] using observed_mass (1/2) q E 0

theorem likelihood_row (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < 1)
    {u : Word m} (hu : shell t ε ε u) :
    rowProduct (1-t) t u ≤ exp (m*likelihoodBudget t p ε)*rowProduct (1-p) p u := by
  have h₀ := sub_pos.mpr ht.2
  have h₁ := sub_pos.mpr hp.2
  have hw : |wordWeight u-m*t| ≤ m*ε := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  let a := log (t/(1-t))-log (p/(1-p))
  have ha : (wordWeight u-m*t)*a ≤ m*ε*|a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  rw [← log_le_log_iff (row_pos h₀ ht.1 u) (mul_pos (exp_pos _) (row_pos h₁ hp.1 u)),
    log_mul (exp_pos _).ne' (row_pos h₁ hp.1 u).ne',log_exp,row_log h₀ ht.1,row_log h₁ hp.1]
  unfold likelihoodBudget bernCost
  unfold a at ha
  simp only [log_div ht.1.ne' h₀.ne',log_div hp.1.ne' h₁.ne'] at ha ⊢
  linarith only [ha]

theorem likelihood_path (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q < 1) (E : FeedbackEncoder M m) (i : Fin M) (z : Trace m)
    (hu : shell t ε ε (traceMask E i z)) :
    path (observed t q E i) z ≤ exp (m*likelihoodBudget t p ε) * path (observed p q E i) z := by
  rw [trace_row,trace_row,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (likelihood_row hp ht hu)
    (Finset.prod_nonneg fun _ _ => by split <;> linarith [hq.1,hq.2])

theorem likelihood_tail (ht : 0 < t ∧ t < 1) (hq : 0 < q ∧ q < 1) (he : 0 < ε)
    (hl : 0 < t-ε) (hu : t+ε < 1) (E : FeedbackEncoder M m) (i : Fin M) (z : Trace m)
    (h : ¬shell t ε ε (traceMask E i z)) :
    path (observed t q E i) z ≤ exp (-(m:ℝ)*(2*ε^2)) *
      (path (observed (t-ε) q E i) z + path (observed (t+ε) q E i) z) := by
  rw [trace_row,trace_row,trace_row,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (outside_shell ht he hl hu h)
    (Finset.prod_nonneg fun _ _ => by split <;> linarith [hq.1,hq.2])

end
open Lean Elab Command in
run_cmd do
  for result in #[``reference_mass,``likelihood_path,``likelihood_tail,``trace_row,
    ``trace_fair,``likelihood_row] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M m l : ℕ} {p q t ε : ℝ}

def listCharge (p q : ℝ) (L : ℕ) (E : FeedbackEncoder M l) (D : Decoder M l)
    (i : Fin M) (z : Trace m) :=
  if i ∈ residualList p q L E D then referencePath q z else 0

theorem list_mass_bound (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (L : ℕ) (hL : 0 < L) (E : Trace m → FeedbackEncoder M l) (D : Trace m → Decoder M l) :
    ∑ i, ∑ z, listCharge p q L (E z) (D z) i z ≤ (L:ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ z : Trace m, (L:ℝ)*referencePath q z := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hz : 0 ≤ referencePath q z := Finset.prod_nonneg fun _ _ =>
        mul_nonneg (by norm_num) (by split <;> linarith [hq.1,hq.2])
      unfold listCharge
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have he (s : Finset (Fin M)) : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (residual_list_bound hp hq (E z) (D z) hL).le) hz
    _ = _ := by rw [← Finset.mul_sum,reference_mass,mul_one]

theorem list_path (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q < 1) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (P : FeedbackEncoder M m) (E : FeedbackEncoder M l) (D : Decoder M l)
    (L : ℕ) (hd : 0 ≤ noisyMinError p q l L) (i : Fin M) (z : Trace m) :
    let W := fun r => path (observed r q P i) z
    let B := noisyMinError p q l L
    B * W t ≤ exp (m*likelihoodBudget t p ε) * (W p * messageError p q E D i) +
      B * exp (m*likelihoodBudget t (1/2) ε) * listCharge p q L E D i z +
      B * exp (-(m:ℝ)*(2*ε^2)) * (W (t-ε) + W (t+ε)) := by
  intro W B
  have h₀ : 0 ≤ W p * messageError p q E D i :=
    mul_nonneg (observed_nonneg hp hq P i z) (row_error_nonneg hp hq E D i)
  have h₁ : 0 ≤ listCharge p q L E D i z := by
    unfold listCharge
    split
    · rw [← trace_fair q P i]
      exact observed_nonneg (by norm_num) hq _ _ _
    · exact le_rfl
  have h₂ : 0 ≤ W (t-ε) + W (t+ε) := add_nonneg
    (observed_nonneg ⟨hl,by linarith⟩ hq _ _ _) (observed_nonneg ⟨by linarith,hu⟩ hq _ _ _)
  have hB : 0 ≤ B := hd
  by_cases hs : shell t ε ε (traceMask P i z)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    by_cases hi : i ∈ residualList p q L E D
    · refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le h₀) ?_
      rw [listCharge,if_pos hi,mul_assoc,← trace_fair q P i]
      exact mul_le_mul_of_nonneg_left (likelihood_path (by norm_num) ht hq P i z hs) hB
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have h₃ : B ≤ messageError p q E D i := le_of_not_gt fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      calc
        _ ≤ B * (exp (m*likelihoodBudget t p ε)*W p) :=
          mul_le_mul_of_nonneg_left (likelihood_path hp ht hq P i z hs) hB
        _ = exp (m*likelihoodBudget t p ε)*(W p*B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
          (observed_nonneg hp hq _ _ _)) (exp_pos _).le
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (likelihood_tail ht hq he hl hu P i z hs) hB

end
open Lean Elab Command in
run_cmd do
  for result in #[``list_mass_bound,``list_path] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M m l : ℕ} {p q t ε : ℝ}

theorem list_average (hp : 0 < p ∧ p < 1/2) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q < 1/2) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (m l : ℕ) (E : FeedbackEncoder M (m+l)) (D : Decoder M (m+l)) :
    let B := noisyMinError p q l (l+2)
    B*M ≤ exp (m*likelihoodBudget t p ε) * (∑ i, messageError p q E D i) +
      B*exp (m*likelihoodBudget t (1/2) ε) * (l+2:ℝ) +
      B*exp (-(m:ℝ)*(2*ε^2))*((M:ℝ)*2) := by
  intro B
  let P := prefixEncoder m l E
  let F := fun z : Trace m => residualEncoder E z
  let G := fun z : Trace m => residualDecoder D z
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1,by linarith [hq.2]⟩
  have hB : 0 ≤ B := by
    have := hp.1
    have := hq.1
    exact le_trans (by positivity) (noisy_error_lower hp hq (by omega))
  have hi (i) : B * 1 ≤ exp (m*likelihoodBudget t p ε) * messageError p q E D i +
      B*exp (m*likelihoodBudget t (1/2) ε) * (∑ z, listCharge p q (l+2) (F z) (G z) i z) +
      B*exp (-(m:ℝ)*(2*ε^2))*(1+1) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
      list_path hp' ht hq' he hl hu P (F z) (G z) (l+2) hB i z
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,observed_mass] at h
    rw [residual_error p q m l E D i]
    exact h
  have hi' := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hi'
  have hc := list_mass_bound hp' hq' (l+2) (by omega) F G
  push_cast at hc
  linarith only [hi',mul_le_mul_of_nonneg_left hc
    (show 0 ≤ B*exp (m*likelihoodBudget t (1/2) ε) by positivity)]

theorem finite_straight (hp : 0 < p ∧ p < 1/2) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q < 1/2) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (hM : 0 < M) (hc : exp (m*likelihoodBudget t (1/2) ε) * (l+2:ℝ) ≤ M/4)
    (hs : exp (-(m:ℝ)*(2*ε^2)) ≤ 1/8) :
    noisyMinError p q l (l+2)/2 * exp (-(m:ℝ)*likelihoodBudget t p ε) ≤
      noisyMinError p q (m+l) M := by
  obtain ⟨E,D,hD⟩ := noisy_attained (n:=m+l) hM p q
  let B := noisyMinError p q l (l+2)
  have hB : 0 ≤ B := by
    have := hp.1
    have := hq.1
    exact le_trans (by positivity) (noisy_error_lower hp hq (by omega))
  have h := list_average hp ht hq he hl hu m l E D
  have ht' := mul_le_mul_of_nonneg_left hs (mul_nonneg hB (Nat.cast_nonneg (α:=ℝ) M))
  rw [hD]
  change B/2*exp (-(m:ℝ)*likelihoodBudget t p ε) ≤ 1/(M:ℝ)*∑ i, messageError p q E D i
  rw [neg_mul,exp_neg,← div_eq_mul_inv,one_div,← div_eq_inv_mul,
    div_le_div_iff₀ (exp_pos _) (by positivity)]
  change B*M ≤ _ + B*_ * _ + B*_ * _ at h
  linarith only [h,ht',mul_le_mul_of_nonneg_left hc hB]

end
open Lean Elab Command in
run_cmd do
  for result in #[``list_average,``finite_straight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
