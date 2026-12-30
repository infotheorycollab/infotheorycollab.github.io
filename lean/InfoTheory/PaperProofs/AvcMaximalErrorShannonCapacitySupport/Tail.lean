import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # An elementary exponential tail bound for products of finite laws -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]

lemma sum_prod_mul_exp (p g : ι → Y → ℝ) :
    ∑ y : ι → Y, (∏ i, p i (y i)) * Real.exp (∑ i, g i (y i)) =
      ∏ i, ∑ b, p i b * Real.exp (g i b) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.exp_sum, Finset.prod_mul_distrib]

lemma single_mgf (p f : Y → ℝ) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) {c lam : ℝ}
    (hf : ∀ b, |f b| ≤ c) (hlam : 0 ≤ lam) (hsmall : 2 * c * lam ≤ 1) :
    ∑ b, p b * Real.exp (lam * ((∑ b', p b' * f b') - f b)) ≤ Real.exp (4 * lam ^ 2 * c ^ 2) := by
  set μ := ∑ b', p b' * f b' with hμ
  clear_value μ
  have hμc : |μ| ≤ c := by
    calc |μ| ≤ ∑ b, |p b * f b| := by rw [hμ]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, p b * c := Finset.sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (hp0 b)]; exact mul_le_mul_of_nonneg_left (hf b) (hp0 b)
      _ = c := by rw [← Finset.sum_mul, hp1, one_mul]
  have hc : 0 ≤ c := (abs_nonneg _).trans hμc
  have hterm : ∀ b, Real.exp (lam * (μ - f b)) ≤ 1 + lam * (μ - f b) + 4 * lam ^ 2 * c ^ 2 := by
    intro b
    have h1 : |μ - f b| ≤ 2 * c := (abs_sub _ _).trans (by linarith [hf b])
    have h2 : |lam * (μ - f b)| ≤ 2 * c * lam := by
      rw [abs_mul, abs_of_nonneg hlam]; nlinarith
    have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h2.trans hsmall))).2
    have h4 : (lam * (μ - f b)) ^ 2 ≤ (2 * c * lam) ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith
  calc ∑ b, p b * Real.exp (lam * (μ - f b))
      ≤ ∑ b, p b * (1 + lam * (μ - f b) + 4 * lam ^ 2 * c ^ 2) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hterm b) (hp0 b)
    _ = (1 + lam * μ + 4 * lam ^ 2 * c ^ 2) * ∑ b, p b - lam * ∑ b, p b * f b := by
        rw [Finset.mul_sum, Finset.mul_sum _ (fun b => p b * f b) lam, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = 4 * lam ^ 2 * c ^ 2 + 1 := by rw [hp1, ← hμ]; ring
    _ ≤ _ := Real.add_one_le_exp _

open Classical in
/-- Lower tail: a sum of independent terms bounded by `c` falls `τ` per term below a lower bound
`A` of its mean with probability at most `exp(-τ²|ι|/(16c²))`. -/
theorem prod_tail (p f : ι → Y → ℝ) (hp0 : ∀ i b, 0 ≤ p i b) (hp1 : ∀ i, ∑ b, p i b = 1)
    {c τ A : ℝ} (hc : 0 < c) (hf : ∀ i b, |f i b| ≤ c) (hτ : 0 < τ) (hτc : τ ≤ 4 * c)
    (hA : A ≤ ∑ i, ∑ b, p i b * f i b) :
    ∑ y : ι → Y, (if ∑ i, f i (y i) ≤ A - τ * Fintype.card ι then ∏ i, p i (y i) else 0) ≤
      Real.exp (-(τ ^ 2 * Fintype.card ι / (16 * c ^ 2))) := by
  set lam := τ / (8 * c ^ 2) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hsmall : 2 * c * lam ≤ 1 := by
    rw [hlam, show 2 * c * (τ / (8 * c ^ 2)) = τ / (4 * c) by field_simp; ring]
    rw [div_le_one (by positivity)]; exact hτc
  set μ : ι → ℝ := fun i => ∑ b, p i b * f i b with hμ
  have hpt : ∀ y : ι → Y,
      (if ∑ i, f i (y i) ≤ A - τ * Fintype.card ι then ∏ i, p i (y i) else 0) ≤
        Real.exp (-(lam * τ * Fintype.card ι)) *
          ((∏ i, p i (y i)) * Real.exp (∑ i, lam * (μ i - f i (y i)))) := by
    intro y
    have hP : 0 ≤ ∏ i, p i (y i) := Finset.prod_nonneg fun i _ => hp0 i _
    split_ifs with h
    · rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right hP (Real.one_le_exp ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have : τ * Fintype.card ι ≤ ∑ i, μ i - ∑ i, f i (y i) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hlam0]
    · positivity
  calc _ ≤ ∑ y : ι → Y, Real.exp (-(lam * τ * Fintype.card ι)) *
          ((∏ i, p i (y i)) * Real.exp (∑ i, lam * (μ i - f i (y i)))) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = Real.exp (-(lam * τ * Fintype.card ι)) *
          ∏ i, ∑ b, p i b * Real.exp (lam * (μ i - f i b)) := by
        rw [← Finset.mul_sum, sum_prod_mul_exp p (fun i b => lam * (μ i - f i b))]
    _ ≤ Real.exp (-(lam * τ * Fintype.card ι)) * ∏ _i : ι, Real.exp (4 * lam ^ 2 * c ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
          (Real.exp_nonneg _)
        · exact Finset.sum_nonneg fun b _ => mul_nonneg (hp0 i b) (Real.exp_nonneg _)
        · exact single_mgf (p i) (f i) (hp0 i) (hp1 i) (hf i) hlam0 hsmall
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; rw [hlam]; field_simp; ring

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
