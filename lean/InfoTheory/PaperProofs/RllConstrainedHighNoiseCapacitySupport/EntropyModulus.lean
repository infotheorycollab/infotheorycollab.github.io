import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEntropy

/-! Lemma 3(e) with maximum pointwise distance, including zero atoms.
All entropies in the conclusion are converted to nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Real Finset InfoTheory.Known InfoTheory.Bridge
noncomputable section

lemma eta_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    negMulLog x-negMulLog y ≤ (y-x)*(log y+1) := by
  unfold negMulLog
  rcases hx.eq_or_lt with h|h
  · rw [← h] at hy ⊢
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos (h.trans_le hy) h)
  rw [Real.log_div (h.trans_le hy).ne' h.ne'] at hh
  have ht := mul_le_mul_of_nonneg_right hh h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at ht
  linarith only [ht]

lemma eta_split {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    negMulLog y-negMulLog x ≤ negMulLog (y-x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rcases hy.eq_or_lt with he|he
  · simp [he]
  have hp := sub_pos.mpr he
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log h hy) h.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hp (sub_le_self y hx)) hp.le
  unfold negMulLog
  linarith only [h1,h2]

lemma eta_ordered {x y δ : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (hd : y-x ≤ δ) (hu : δ ≤ 1/exp 1) :
    |negMulLog x-negMulLog y| ≤ negMulLog δ := by
  have hz := sub_nonneg.mpr h
  rcases (hz.trans hd).eq_or_lt with h0|h0
  · have he : x = y := by linarith
    simp [he,← h0]
  rw [one_div,← Real.exp_neg] at hu
  have hh := Real.log_le_log h0 hu
  rw [Real.log_exp] at hh
  have ht := eta_step hz hd
  have hv : negMulLog (y-x) ≤ negMulLog δ := by
    linarith only [ht,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd)
      (by linarith : log δ+1 ≤ 0)]
  have he : δ ≤ negMulLog δ := by
    unfold negMulLog
    linarith only [mul_le_mul_of_nonneg_left hh h0.le]
  rw [abs_le]
  refine ⟨by linarith only [eta_split hx h,hv],?_⟩
  linarith only [he,hd,eta_step hx h,mul_nonpos_of_nonneg_of_nonpos hz
    (Real.log_nonpos (hx.trans h) hy)]

lemma entropy_nats_sum {A : Type} [Fintype A] (P : ProbDist A) :
    Real.log 2 * shannonEntropy P = ∑ x, negMulLog (P.pmf x) := by
  rw [shannonEntropy,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [negPLogP_eq_negMulLog (P.nonneg x),mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem entropy_pointwise {A : Type} [Fintype A] (P Q : ProbDist A) {δ : ℝ}
    (hd : ∀ x, |P.pmf x-Q.pmf x| ≤ δ) (hu : δ ≤ 1/exp 1) :
    |Real.log 2 * shannonEntropy P-Real.log 2 * shannonEntropy Q| ≤
      Fintype.card A * negMulLog δ := by
  rw [entropy_nats_sum,entropy_nats_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro x _
  rcases le_total (P.pmf x) (Q.pmf x) with h|h
  · exact eta_ordered (P.nonneg _) h (pmf_le_one Q x) (by linarith only [(abs_le.mp (hd x)).1]) hu
  rw [abs_sub_comm]
  exact eta_ordered (Q.nonneg _) h (pmf_le_one P x) (abs_le.mp (hd x)).2 hu

end
run_cmd do
  for result in #[``eta_step, ``eta_split, ``eta_ordered, ``entropy_nats_sum,
      ``entropy_pointwise] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
