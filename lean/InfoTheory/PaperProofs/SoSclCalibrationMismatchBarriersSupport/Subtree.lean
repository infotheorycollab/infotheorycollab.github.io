module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.FixedRate

/-! Quantitative finite-tree form of the subtree selection argument. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Tree
open scoped Classical
open Real

def variance (x : ℝ) := x*(1-x)

theorem bias {M K h y C : ℝ} (hm : 0 ≤ M) (hy : 0 ≤ y) (hyh : y ≤ h)
    (hh : h ≤ 1) (hc : 2 ≤ C) (hk : K ≤ M) (hk' : K ≤ C/2 * M * (1-h)) :
    K - M*(1-y) ≤ C*M*variance y + C*M*(h-y) := by
  have hh' := hy.trans hyh
  have c0 : 0 ≤ C := by linarith
  have h1 : K-M*(1-h) ≤ C*M*variance h := by
    unfold variance
    by_cases hl : h ≤ 1/2
    · have h2 : 1 ≤ C*(1-h) :=
        by nlinarith
      linarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hm hh')]
    have h2 := mul_le_mul_of_nonneg_right (le_of_not_ge hl) (mul_nonneg
      (mul_nonneg c0 hm) (sub_nonneg.mpr hh))
    linarith [mul_nonneg hm (sub_nonneg.mpr hh)]
  have h2 : variance h ≤ variance y + (h-y) := by
    unfold variance
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg c0 hm), mul_le_mul_of_nonneg_left hyh hm]

variable {B : Type*} [Fintype B]

def good (y : B → ℝ) (δ : ℝ) := Finset.univ.filter fun b => δ ≤ variance (y b)

/-- A single finite inequality tests both kinds of envelope in Theorem 7.
The threshold tails outside the selected set are charged to g. -/
theorem select (K h y : B → ℝ) (M C D ε δ a b : ℝ) (f g : ℝ → ℝ)
    (hm : 0 ≤ M) (hc : 2 ≤ C) (he : 0 ≤ ε)
    (upgrade : ∀ i, 0 ≤ y i ∧ y i ≤ h i ∧ h i ≤ 1)
    (count : ∀ i, K i ≤ M ∧ K i ≤ C/2 * M * (1-h i))
    (total : -(D+1) ≤ ∑ i, (K i - M*(1-y i)))
    (drift : (∑ i, M*(h i-y i)) = D)
    (lower : ∀ i, f (y i) ≤ √(variance (y i)))
    (gn : ∀ i, 0 ≤ g (y i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (tails : ∀ i, variance (y i) < δ →
      variance (y i) ≤ a * g (y i) ∧ f (y i) ≤ b * g (y i))
    (margin : (C+1)*D+1 + (C*M*a+ε*√M*b)*(∑ i, g (y i)) <
      ε*√M*(∑ i, f (y i))) :
    ∃ i ∈ good y δ, 0 < K i - M*(1-y i) + ε * √(M*variance (y i)) := by
  by_contra! hbad
  have c0 : 0 ≤ C := by linarith
  have step (i : B) : K i - M*(1-y i) + ε*√M*f (y i) ≤
      C*(M*(h i-y i)) + (C*M*a+ε*√M*b)*g (y i) := by
    by_cases hi : δ ≤ variance (y i)
    · have hi' := hbad i (by simp [good, hi])
      rw [Real.sqrt_mul hm] at hi'
      have h0 := mul_nonneg c0 (mul_nonneg hm (sub_nonneg.mpr (upgrade i).2.1))
      have h1 := mul_nonneg (show 0 ≤ C*M*a+ε*√M*b by positivity) (gn i)
      linarith [mul_le_mul_of_nonneg_left (lower i) (show 0 ≤ ε*√M by positivity)]
    obtain ⟨hy,hyh,hh⟩ := upgrade i
    have h0 := bias hm hy hyh hh hc (count i).1 (count i).2
    obtain ⟨h1,h2⟩ := tails i (lt_of_not_ge hi)
    linarith only [h0, mul_le_mul_of_nonneg_left h1 (mul_nonneg c0 hm),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ ε*√M by positivity)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    drift, ← Finset.mul_sum] at h
  linarith only [total, h, margin]


omit [Fintype B] in
theorem iterate (child : B → Bool → B) (f : B → ℝ) (r : ℝ)
    (step : ∀ i, r * f i ≤ (f (child i false) + f (child i true))/2)
    (hr : 0 ≤ r) (i : B) (k : ℕ) :
    r^k * f i ≤ (∑ p : Fin k → Bool, f (List.foldl child i (List.ofFn p)))/2^k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => Bool), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons]
    rw [pow_succ, pow_succ, div_mul_eq_div_div, add_div]
    have h := mul_le_mul_of_nonneg_left (step i) (pow_nonneg hr k)
    linarith only [ih (child i false), ih (child i true), h]

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Tree
