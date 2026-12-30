import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds
import InfoTheory.Bridge.ContinuityAndShearer

/-! Entropy and cross-entropy continuity under the change of warden law. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z]

private theorem finiteTV_eq_tvDistance (P Q : ProbDist Z) :
    finiteTV P.pmf Q.pmf = tvDistance P Q := by
  unfold finiteTV tvDistance
  ring

private theorem expectation_sub_le_tv (P Q : ProbDist Z) (f : Z → ℝ)
    (hf₀ : ∀ z, 0 ≤ f z) (hf₁ : ∀ z, f z ≤ 1) :
    (∑ z, f z * P.pmf z) - (∑ z, f z * Q.pmf z) ≤ tvDistance P Q := by
  have h := randomizedTest_power_excess_le P Q f hf₀ hf₁
    (lambda := 1) zero_le_one (le_refl (∑ z, f z * Q.pmf z))
  simpa only [sub_self, mul_zero, zero_add, one_mul,
    ← finiteTV_eq_null_shortfall, finiteTV_eq_tvDistance] using h

/-- For a bounded nonnegative cost, changing the law by TV at most ξ
changes its expectation by at most ξ times the cost range. -/
theorem warden_expectation_abs_le (P Q : ProbDist Z) (f : Z → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf₀ : ∀ z, 0 ≤ f z) (hfC : ∀ z, f z ≤ C) :
    |(∑ z, f z * P.pmf z) - (∑ z, f z * Q.pmf z)| ≤ C * tvDistance P Q := by
  rcases hC.eq_or_lt with rfl | hC
  · have hzero (z : Z) : f z = 0 := le_antisymm (hfC z) (hf₀ z)
    simp [hzero]
  let g := fun z => f z / C
  have hg₀ (z : Z) : 0 ≤ g z := div_nonneg (hf₀ z) hC.le
  have hg₁ (z : Z) : g z ≤ 1 := (div_le_one hC).2 (hfC z)
  have he (R : ProbDist Z) :
      (∑ z, f z * R.pmf z) = C * ∑ z, g z * R.pmf z := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold g
    field_simp
  rw [he P, he Q, ← mul_sub, abs_mul, abs_of_pos hC]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hQP := expectation_sub_le_tv Q P g hg₀ hg₁
  rw [tvDistance_comm Q P] at hQP
  exact abs_le.mpr ⟨by linarith only [hQP], expectation_sub_le_tv P Q g hg₀ hg₁⟩

/-- Entropy continuity in nats against the same TV cost. The sharper
library estimate uses |Z| − 1, so this also handles one-symbol alphabets. -/
theorem warden_entropy_abs_le (P Q : ProbDist Z) (hZ : 1 ≤ Fintype.card Z) :
    |Real.log 2 * shannonEntropy P - Real.log 2 * shannonEntropy Q| ≤
      tvDistance P Q * Real.log (Fintype.card Z : ℝ) +
        Real.log 2 * binaryEntropy (tvDistance P Q) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hZ
  have hle : max (1 : ℝ) ((Fintype.card Z : ℝ) - 1) ≤ Fintype.card Z :=
    max_le hc (sub_le_self _ zero_le_one)
  have hsharp := shannonEntropy_continuity_sharp P Q
  have hmono := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle)
      hlog.le)
    (tvDistance_nonneg P Q)
  rw [← mul_sub, abs_mul, abs_of_pos hlog]
  have h := mul_le_mul_of_nonneg_left
    (hsharp.trans (add_le_add hmono le_rfl)) hlog.le
  have hcancel : Real.log 2 * (tvDistance P Q * (Real.log (Fintype.card Z : ℝ) / Real.log 2)) =
      tvDistance P Q * Real.log (Fintype.card Z : ℝ) := by
    rw [mul_left_comm, mul_comm (Real.log 2), div_mul_cancel₀ _ hlog.ne']
  rwa [mul_add, hcancel] at h

private theorem klNats_eq_entropy_cross (P N : ProbDist Z) (hN : ∀ z, 0 < N.pmf z) :
    klNats P N = -Real.log 2 * shannonEntropy P + ∑ z, (-Real.log (N.pmf z)) * P.pmf z := by
  rw [klNats_eq_sum, shannonEntropy, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hp : P.pmf z ≤ 0
  · have hz := le_antisymm hp (P.nonneg z)
    simp [negPLogP, hz]
  · rw [if_neg hp, negPLogP, if_neg hp, Real.log_div (lt_of_not_ge hp).ne' (hN z).ne']
    unfold log2
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

/-- KL against a fixed full-support reference, with its entropy
and bounded cross-entropy contributions. -/
theorem warden_kl_abs_le (P Q N : ProbDist Z) (hN : ∀ z, 0 < N.pmf z)
    (hZ : 1 ≤ Fintype.card Z) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ z, -Real.log (N.pmf z) ≤ C) :
    |klNats P N - klNats Q N| ≤
      tvDistance P Q * Real.log (Fintype.card Z : ℝ) +
        Real.log 2 * binaryEntropy (tvDistance P Q) + C * tvDistance P Q := by
  rw [klNats_eq_entropy_cross P N hN, klNats_eq_entropy_cross Q N hN]
  let f := fun z => -Real.log (N.pmf z)
  let H := fun R : ProbDist Z => Real.log 2 * shannonEntropy R
  have hneg (z : Z) : 0 ≤ f z :=
    neg_nonneg.mpr (Real.log_nonpos (hN z).le (pmf_le_one N z))
  change |-(Real.log 2) * shannonEntropy P + (∑ z, f z * P.pmf z) -
    (-(Real.log 2) * shannonEntropy Q + (∑ z, f z * Q.pmf z))| ≤ _
  have he : -(Real.log 2) * shannonEntropy P + (∑ z, f z * P.pmf z) -
      (-(Real.log 2) * shannonEntropy Q + (∑ z, f z * Q.pmf z)) =
      (H Q - H P) + ((∑ z, f z * P.pmf z) - (∑ z, f z * Q.pmf z)) := by
    unfold H
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ (warden_expectation_abs_le P Q f hC hneg hc))
  rw [abs_sub_comm]
  exact warden_entropy_abs_le P Q hZ

/-- The change in KL to the innocent product law after pruning. -/
theorem warden_product_kl_abs_le (Q₀ : ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (hZ : 1 ≤ Fintype.card Z)
    {n : ℕ} (P Q : ProbDist (Fin n → Z)) {L : ℝ} (hL : 0 ≤ L)
    (hcost : ∀ z, -Real.log (Q₀.pmf z) ≤ L) :
    |klNats P (iidDist Q₀ n) - klNats Q (iidDist Q₀ n)| ≤
      tvDistance P Q * ((n : ℝ) * Real.log (Fintype.card Z : ℝ)) +
        Real.log 2 * binaryEntropy (tvDistance P Q) + ((n : ℝ) * L) * tvDistance P Q := by
  have hN (x : Fin n → Z) : 0 < (iidDist Q₀ n).pmf x := by
    change 0 < ∏ i, Q₀.pmf (x i)
    exact prod_pos fun i _ => hQ₀ (x i)
  classical
  have hcard : 1 ≤ Fintype.card (Fin n → Z) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (one_le_pow₀ hZ (n := n))
  have hcost' (x : Fin n → Z) : -Real.log ((iidDist Q₀ n).pmf x) ≤ (n : ℝ) * L := by
    change -Real.log (∏ i : Fin n, Q₀.pmf (x i)) ≤ (n : ℝ) * L
    rw [Real.log_prod (fun i _ => (hQ₀ (x i)).ne'), ← sum_neg_distrib]
    exact (sum_le_sum fun i _ => hcost (x i)).trans_eq (by simp [nsmul_eq_mul])
  have h := warden_kl_abs_le P Q (iidDist Q₀ n) hN hcard (by positivity) hcost'
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``warden_expectation_abs_le, ``warden_entropy_abs_le, ``warden_kl_abs_le,
      ``warden_product_kl_abs_le] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
