import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingBounds

/-! Scalar conversion to the constants of Lemma 6. The recurrence
tracks a bounded signed harmonic extension of the two alternating states. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

lemma return_iterate {C : ℕ → ℝ} {β d q μ : ℝ}
    (hμ : |μ| ≤ 1) (h0 : C 0 = 1-β)
    (h1 : |C 1+(1-β)| ≤ 2*q)
    (h2 : ∀ k, |C (k+2)-μ*C k| ≤ 2*q*(β+d))
    (hq : 0 ≤ q) (k : ℕ) :
    |(-1:ℝ)^k*C k-(1-β)*μ^(k/2)| ≤ (k/2:ℕ)*(2*q*(β+d))+2*q := by
  induction k using Nat.twoStepInduction with
  | zero => simp [h0,hq]
  | one =>
    norm_num
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  | more k ih _ =>
    have h := h2 k
    have hk : (k+2)/2 = k/2+1 := by omega
    rw [hk, Nat.cast_add,Nat.cast_one,pow_succ μ]
    have he : (-1:ℝ)^(k+2)*C (k+2)-(1-β)*(μ^(k/2)*μ) =
        (-1:ℝ)^k*(C (k+2)-μ*C k)+μ*((-1:ℝ)^k*C k-(1-β)*μ^(k/2)) := by
      rw [pow_add]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hu := mul_le_of_le_one_left (abs_nonneg ((-1:ℝ)^k*C k-(1-β)*μ^(k/2))) hμ
    linarith only [h,ih,hu]

lemma return_minimum {β q : ℝ} (hb : 0 ≤ β) (hq : 0 ≤ q)
    (k : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    2*min β (k*q) ≤ k*β/(2*w)+2*w*q := by
  have hp : 0 < w := by linarith
  have h0 := min_le_left β (k*q)
  have h1 := min_le_right β (k*q)
  have hx : 2*w*(2*min β (k*q)) ≤ k*β+4*w^2*q := by
    by_cases hk : k = 0
    · simp [hk,min_eq_right hb]
      positivity
    have hp' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply le_of_mul_le_mul_left _ hp'
    have h2 := mul_nonneg (sq_nonneg (2*w-k)) (le_min hb (mul_nonneg hp'.le hq))
    linarith only [h2,mul_le_mul_of_nonneg_left h0 (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (2*w))]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [hx]

theorem return_error {C : ℕ → ℝ} {β d q μ r : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hμ : |μ| ≤ 1) (hr : |r| ≤ 1) (h0 : C 0 = 1-β)
    (h1 : |C 1+(1-β)| ≤ 2*q)
    (h2 : ∀ k, |C (k+2)-μ*C k| ≤ 2*q*(β+d))
    (k : ℕ) (he : |r-(-1:ℝ)^k*C k| ≤ β+2*min β (k*q))
    {w : ℝ} (hw : 1 ≤ w) :
    |r-μ^(k/2)| ≤ 2*β+(4+2*((k/2:ℕ)+1:ℝ)*(β+d))/w+4*w*q := by
  have hp : 0 < w := by linarith
  have hm : |μ^(k/2)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hμ
  by_cases hs : 1/2 ≤ w*q
  · apply (abs_sub _ _).trans
    linarith [show 0 ≤ (4+2*((k/2:ℕ)+1:ℝ)*(β+d))/w by positivity]
  have hi := return_iterate hμ h0 h1 h2 hq k
  have h3 : |(1-β)*μ^(k/2)-μ^(k/2)| ≤ β := by
    rw [show (1-β)*μ^(k/2)-μ^(k/2) = -β*μ^(k/2) by ring,
      abs_mul,abs_neg,abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb hm
  have h4 := abs_sub_le r ((-1:ℝ)^k*C k) ((1-β)*μ^(k/2))
  have h5 := abs_sub_le r ((1-β)*μ^(k/2)) (μ^(k/2))
  have h6 := return_minimum hb hq k hw
  have h7 : (k/2:ℕ)*(2*q*(β+d)) ≤ (k/2:ℕ)*(β+d)/w := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (show w*q ≤ 1/2 by linarith)
      (show 0 ≤ (k/2:ℕ)*(β+d) by positivity)]
  have h8 : k*β/(2*w)+(k/2:ℕ)*(β+d)/w ≤ (4+2*((k/2:ℕ)+1:ℝ)*(β+d))/w := by
    have hn : (k:ℝ) ≤ 2*((k/2:ℕ)+1:ℝ) := by exact_mod_cast (show k ≤ 2*(k/2+1) by omega)
    field_simp
    linarith [mul_le_mul_of_nonneg_right hn hb,show 0 ≤ (k/2:ℕ)*d by positivity]
  linarith only [h3,h4,h5,h6,h7,h8,hi,he,mul_le_mul_of_nonneg_right hw hq]

end
run_cmd do
  for result in #[``return_iterate, ``return_minimum, ``return_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
