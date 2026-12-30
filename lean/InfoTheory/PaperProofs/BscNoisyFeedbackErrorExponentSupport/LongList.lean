import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.HighRateBoundary

/-! Finite list converse with arbitrary residual list size and fair echoes. -/


namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {M m l : ℕ} {p q t ε : ℝ}

theorem long_list_average (hp : 0 < p ∧ p < 1/2) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q ≤ 1/2) {L : ℕ} (hL : 2 ≤ L) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (m l : ℕ) (E : FeedbackEncoder M (m+l)) (D : Decoder M (m+l)) :
    let B := noisyMinError p q l L
    B*M ≤ exp (m*likelihoodBudget t p ε) * (∑ i, messageError p q E D i) +
      B*exp (m*likelihoodBudget t (1/2) ε) * (L:ℝ) +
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
    exact le_trans (by positivity) (closed_path hp ⟨hq.1.le,hq.2⟩ hL)
  have hi (i) : B * 1 ≤ exp (m*likelihoodBudget t p ε) * messageError p q E D i +
      B*exp (m*likelihoodBudget t (1/2) ε) * (∑ z, listCharge p q L (F z) (G z) i z) +
      B*exp (-(m:ℝ)*(2*ε^2))*(1+1) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
      list_path hp' ht hq' he hl hu P (F z) (G z) L hB i z
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,observed_mass] at h
    rw [residual_error p q m l E D i]
    exact h
  have hi' := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hi'
  have hc := list_mass_bound hp' hq' L (by omega) F G
  linarith only [hi',mul_le_mul_of_nonneg_left hc
    (show 0 ≤ B*exp (m*likelihoodBudget t (1/2) ε) by positivity)]

theorem long_list_straight (hp : 0 < p ∧ p < 1/2) (ht : 0 < t ∧ t < 1)
    (hq : 0 < q ∧ q ≤ 1/2) {L : ℕ} (hL : 2 ≤ L) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (hM : 0 < M) (hc : exp (m*likelihoodBudget t (1/2) ε) * (L:ℝ) ≤ M/4)
    (hs : exp (-(m:ℝ)*(2*ε^2)) ≤ 1/8) :
    noisyMinError p q l L/2 * exp (-(m:ℝ)*likelihoodBudget t p ε) ≤
      noisyMinError p q (m+l) M := by
  obtain ⟨E,D,hD⟩ := noisy_attained (n:=m+l) hM p q
  let B := noisyMinError p q l L
  have hB : 0 ≤ B := by
    have := hp.1
    have := hq.1
    exact le_trans (by positivity) (closed_path hp ⟨hq.1.le,hq.2⟩ hL)
  have h := long_list_average hp ht hq hL he hl hu m l E D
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
  for result in #[``long_list_average,``long_list_straight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
