import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.AltSum

/-!
# Positivity of truncated exponential series `E_q(-u)` on `[0,2]`
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- Alternating sums of a nonnegative nonincreasing tail lie in `[0, t_m]`. -/
lemma alt_bracket (t : ℕ → ℝ) :
    ∀ L m, (∀ i, m ≤ i → t (i + 1) ≤ t i) → (∀ i, m ≤ i → 0 ≤ t i) →
      0 ≤ ∑ j ∈ range L, (-1 : ℝ) ^ j * t (m + j) ∧
      ∑ j ∈ range L, (-1 : ℝ) ^ j * t (m + j) ≤ t m := by
  intro L
  induction L with
  | zero => intro m _ hnn; simp [hnn m le_rfl]
  | succ L ih =>
    intro m hdec hnn
    obtain ⟨h1, h2⟩ := ih (m + 1) (fun i hi => hdec i (by omega)) (fun i hi => hnn i (by omega))
    rw [Finset.sum_range_succ']
    have e : ∑ j ∈ range L, (-1 : ℝ) ^ (j + 1) * t (m + (j + 1)) =
        -∑ j ∈ range L, (-1 : ℝ) ^ j * t (m + 1 + j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [pow_succ, show m + (j + 1) = m + 1 + j by ring]; ring
    rw [e]
    have h3 := hdec m le_rfl
    simp only [pow_zero, one_mul, add_zero]
    constructor <;> linarith

lemma Ep_neg_eq (q : ℕ) (u : ℝ) :
    Ep q (-u) = ∑ i ∈ range (q + 1), (-1 : ℝ) ^ i * (u ^ i / (i.factorial : ℝ)) := by
  unfold Ep; apply Finset.sum_congr rfl; intro i _; rw [neg_pow]; ring

/-- Splitting off a decreasing tail: `E_q(-u) ≥ E_{m}(-u)` for odd `m`... in the form needed. -/
lemma Ep_ge_of_tail {u : ℝ} (hu0 : 0 ≤ u) {m q : ℕ} (hmq : m ≤ q) (hm : Even (m + 1))
    (hdec : ∀ i, m + 1 ≤ i → u ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ u ^ i / (i.factorial : ℝ)) :
    Ep m (-u) ≤ Ep q (-u) := by
  rw [Ep_neg_eq, Ep_neg_eq]
  rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ q + 1 by omega), Finset.sum_Ico_eq_sum_range]
  have hb := (alt_bracket (fun i => u ^ i / (i.factorial : ℝ)) (q + 1 - (m + 1)) (m + 1) hdec
    (fun i _ => by positivity)).1
  have e : ∑ k ∈ range (q + 1 - (m + 1)), (-1 : ℝ) ^ (m + 1 + k) *
      (u ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) =
      ∑ j ∈ range (q + 1 - (m + 1)), (-1 : ℝ) ^ j * (u ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)) := by
    apply Finset.sum_congr rfl; intro j _
    rw [pow_add, hm.neg_one_pow, one_mul]
  rw [e]; linarith

lemma pow_div_fact_succ_le {u : ℝ} (hu0 : 0 ≤ u) {i : ℕ} (hi : u ≤ (i : ℝ) + 1) :
    u ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ u ^ i / (i.factorial : ℝ) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hf : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ (by positivity) hf]
  have : u ^ i * u * (i.factorial : ℝ) ≤ u ^ i * (((i : ℝ) + 1) * (i.factorial : ℝ)) := by
    have hp : 0 ≤ u ^ i := by positivity
    have h1 : u ^ i * u ≤ u ^ i * ((i : ℝ) + 1) := mul_le_mul_of_nonneg_left hi hp
    have h2 := mul_le_mul_of_nonneg_right h1 hf.le
    linarith
  linarith

/-- `E_q(-u) ≥ 1/15` for `q ≥ 4`, `0 ≤ u ≤ 2`. -/
lemma Ep_ge_ge4 {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) {q : ℕ} (hq : 4 ≤ q) : 1 / 15 ≤ Ep q (-u) := by
  have hg : 0 ≤ u ^ 4 - 3 * u ^ 3 + 14 * u ^ 2 - 32 * u + 56 := by
    nlinarith [mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu2), sq_nonneg (u - 1),
      sq_nonneg (u ^ 2 - 4)]
  have e5 : Ep 5 (-u) = 1 / 15 + (2 - u) * (u ^ 4 - 3 * u ^ 3 + 14 * u ^ 2 - 32 * u + 56) / 120 := by
    simp [Ep, Finset.sum_range_succ, Nat.factorial]; ring
  have h5 : 1 / 15 ≤ Ep 5 (-u) := by
    rw [e5]; have := mul_nonneg (sub_nonneg.2 hu2) hg; linarith
  have hdec : ∀ i, 6 ≤ i → u ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ u ^ i / (i.factorial : ℝ) := by
    intro i hi
    apply pow_div_fact_succ_le hu0
    have : (6 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  rcases Nat.lt_or_ge q 5 with hq5 | hq5
  · have : q = 4 := by omega
    subst this
    have : Ep 4 (-u) = Ep 5 (-u) + u ^ 5 / 120 := by
      simp [Ep, Finset.sum_range_succ, Nat.factorial]; ring
    rw [this]; have : 0 ≤ u ^ 5 / 120 := by positivity
    linarith
  · exact h5.trans (Ep_ge_of_tail hu0 hq5 (by decide) hdec)

/-- `E_q(-u) ≥ 1/3` for `q ≥ 2`, `0 ≤ u ≤ 1`. -/
lemma Ep_ge_le1 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {q : ℕ} (hq : 2 ≤ q) : 1 / 3 ≤ Ep q (-u) := by
  have e3 : Ep 3 (-u) = 1 / 3 + (1 - u) * (4 - 2 * u + u ^ 2) / 6 := by
    simp [Ep, Finset.sum_range_succ, Nat.factorial]; ring
  have h3 : 1 / 3 ≤ Ep 3 (-u) := by
    rw [e3]
    have : 0 ≤ (1 - u) * (4 - 2 * u + u ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (u - 1)])
    linarith
  have hdec : ∀ i, 4 ≤ i → u ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ u ^ i / (i.factorial : ℝ) := by
    intro i hi
    apply pow_div_fact_succ_le hu0
    have : (4 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · have : q = 2 := by omega
    subst this
    have e2 : Ep 2 (-u) = 1 / 3 + (2 / 3 - u + u ^ 2 / 2) := by
      simp [Ep, Finset.sum_range_succ, Nat.factorial]; ring
    rw [e2]; nlinarith [sq_nonneg (u - 1)]
  · exact h3.trans (Ep_ge_of_tail hu0 hq3 (by decide) hdec)

end InfoTheory.PaperProofs.JohnsonLpTransition
