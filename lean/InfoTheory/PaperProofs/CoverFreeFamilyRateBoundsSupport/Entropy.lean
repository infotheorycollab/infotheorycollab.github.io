import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Defs

/-!
# Elementary facts about `h₂` and `b₁(m,p)`

Nonnegativity, boundedness, continuity, strict concavity of `b₁(m,·)`, the Gibbs-type bound
`b₁(m,p) ≤ log₂(1+a_m)` with equality at `p_max(m)`, and strict monotonicity of `b₁(m,·)`
on `[0, p_max(m)]` (Section II of the paper).
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma h2_zero : h2 0 = 0 := by simp [h2]
lemma h2_one : h2 1 = 0 := by simp [h2]

lemma h2_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ h2 p :=
  div_nonneg (binEntropy_nonneg h0 h1) log_two_pos'.le

lemma h2_le_one (p : ℝ) : h2 p ≤ 1 := by
  rw [h2, div_le_one log_two_pos']
  exact binEntropy_le_log_two

lemma continuous_h2 : Continuous h2 := by
  unfold h2; fun_prop

lemma continuous_b1 (m : ℕ) : Continuous (b1 m) := by
  unfold b1
  exact (continuous_h2.comp (continuous_id.div_const _)).sub (continuous_id.mul continuous_const)

lemma b1_zero (m : ℕ) : b1 m 0 = 0 := by simp [b1, h2_zero]

lemma b1_one {m : ℕ} : b1 m 1 = 0 := by simp [b1]

lemma inv_nat_mem {m : ℕ} : (1 / (m : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by exact_mod_cast hm)]
  exact_mod_cast hm

lemma div_nat_mem {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    p / (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨div_nonneg hp.1 (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith [hp.2]

lemma b1_le_one (m : ℕ) {p : ℝ} (hp : 0 ≤ p) : b1 m p ≤ 1 := by
  have h := h2_nonneg (inv_nat_mem (m := m)).1 (inv_nat_mem (m := m)).2
  have := h2_le_one (p / m)
  unfold b1; nlinarith

/-- `b₁(m,·)` is strictly concave on `[0,1]` for `m ≥ 1`. -/
lemma b1_strictConcaveOn {m : ℕ} (hm : 1 ≤ m) : StrictConcaveOn ℝ (Icc 0 1) (b1 m) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm := div_nat_mem hm hx
  have hym := div_nat_mem hm hy
  have hne : x / (m : ℝ) ≠ y / m := by
    intro h; apply hxy; field_simp at h; exact h
  have hc := strictConcave_binEntropy.2 hxm hym hne ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have key : (a * x + b * y) / (m : ℝ) = a * (x / m) + b * (y / m) := by
    field_simp
  unfold b1 h2
  rw [key]
  have hl := log_two_pos'
  have : a * (binEntropy (x / m)) + b * binEntropy (y / m) < binEntropy (a * (x / m) + b * (y / m)) :=
    hc
  have h3 : a * (binEntropy (x / ↑m) / Real.log 2) + b * (binEntropy (y / ↑m) / Real.log 2)
      < binEntropy (a * (x / ↑m) + b * (y / ↑m)) / Real.log 2 := by
    have h4 := div_lt_div_of_pos_right this hl
    rw [add_div, mul_div_assoc, mul_div_assoc] at h4
    exact h4
  nlinarith

lemma b1_concaveOn {m : ℕ} (hm : 1 ≤ m) : ConcaveOn ℝ (Icc 0 1) (b1 m) :=
  (b1_strictConcaveOn hm).concaveOn

lemma b1_nonneg {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ b1 m p := by
  have h := (b1_concaveOn hm).2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.mpr hp.2) hp.1 (by ring)
  simp only [smul_eq_mul, b1_zero, b1_one, mul_zero, add_zero, mul_one] at h
  rwa [zero_add] at h

/-- Gibbs-type bound: `h₂(q) + q log₂ a ≤ log₂(1+a)` for `q ∈ [0,1]`, `a > 0`. -/
lemma h2_add_le {q a : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (ha : 0 < a) :
    h2 q + q * Real.logb 2 a ≤ Real.logb 2 (1 + a) := by
  have hl := log_two_pos'
  rcases eq_or_lt_of_le hq.1 with h0 | h0
  · subst h0; simp [h2_zero]
    exact Real.logb_nonneg (by norm_num) (by linarith)
  rcases eq_or_lt_of_le hq.2 with h1 | h1
  · subst h1; simp [h2_one]
    exact Real.logb_le_logb_of_le (by norm_num) ha (by linarith)
  have hS : 0 < 1 + a := by linarith
  have hq1 : 0 < 1 - q := by linarith
  -- work in natural logs
  have key : -q * Real.log q - (1 - q) * Real.log (1 - q) + q * Real.log a ≤ Real.log (1 + a) := by
    have e1 : Real.log (a / (q * (1 + a))) ≤ a / (q * (1 + a)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e2 : Real.log (1 / ((1 - q) * (1 + a))) ≤ 1 / ((1 - q) * (1 + a)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div ha.ne' (by positivity), Real.log_mul h0.ne' hS.ne'] at e1
    rw [Real.log_div one_ne_zero (by positivity), Real.log_mul hq1.ne' hS.ne', Real.log_one] at e2
    have m1 := mul_le_mul_of_nonneg_left e1 h0.le
    have m2 := mul_le_mul_of_nonneg_left e2 hq1.le
    have s1 : q * (a / (q * (1 + a)) - 1) = a / (1 + a) - q := by field_simp
    have s2 : (1 - q) * (1 / ((1 - q) * (1 + a)) - 1) = 1 / (1 + a) - (1 - q) := by field_simp
    have s3 : a / (1 + a) + 1 / (1 + a) = 1 := by
      rw [← add_div, add_comm]; exact div_self hS.ne'
    nlinarith
  have hbe : binEntropy q = -q * Real.log q - (1 - q) * Real.log (1 - q) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]; ring
  unfold h2
  rw [Real.logb, Real.logb, hbe]
  have e : (-q * Real.log q - (1 - q) * Real.log (1 - q)) / Real.log 2 + q * (Real.log a / Real.log 2)
      = (-q * Real.log q - (1 - q) * Real.log (1 - q) + q * Real.log a) / Real.log 2 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right key hl.le

lemma aCoef_pos {m : ℕ} (hm : 2 ≤ m) : 0 < aCoef m := by
  unfold aCoef
  have : (1 : ℝ) < m := by exact_mod_cast hm
  apply div_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

/-- `m h₂(1/m) = -log₂ a_m`. -/
lemma mul_h2_inv {m : ℕ} (hm : 2 ≤ m) : (m : ℝ) * h2 (1 / m) = - Real.logb 2 (aCoef m) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmm : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold h2 aCoef
  rw [Real.logb, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, hcast]
  rw [Real.binEntropy]
  have e1 : (1 / (m : ℝ))⁻¹ = m := by field_simp
  have e2 : (1 - 1 / (m : ℝ)) = ((m : ℝ) - 1) / m := by field_simp
  rw [e1, e2, inv_div, Real.log_div hm0.ne' hmm.ne']
  field_simp
  ring

lemma b1_eq_h2_add {m : ℕ} (hm : 2 ≤ m) (p : ℝ) :
    b1 m p = h2 (p / m) + (p / m) * Real.logb 2 (aCoef m) := by
  have h := mul_h2_inv hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold b1
  have : p * h2 (1 / m) = - (p / m) * Real.logb 2 (aCoef m) := by
    rw [neg_mul, ← mul_neg, ← h]; field_simp
  rw [this]; ring

/-- `b₁(m,p) ≤ log₂(1+a_m)` for `p ∈ [0,1]`, `m ≥ 2`. -/
lemma b1_le_log {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    b1 m p ≤ Real.logb 2 (1 + aCoef m) := by
  rw [b1_eq_h2_add hm]
  exact h2_add_le (div_nat_mem (by omega) hp) (aCoef_pos hm)

lemma one_add_aCoef_mul {m : ℕ} (hm : 2 ≤ m) : ((m : ℝ) - 1) * aCoef m < 1 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold aCoef
  rw [mul_div_assoc', div_lt_one (by positivity)]
  have : ((m : ℝ) - 1) * ((m : ℝ) - 1) ^ (m - 1) = ((m : ℝ) - 1) ^ m := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)

lemma pMax_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pMax m := by
  have := aCoef_pos hm
  unfold pMax; have : (0 : ℝ) < m := by positivity
  positivity

lemma pMax_lt_one {m : ℕ} (hm : 2 ≤ m) : pMax m < 1 := by
  have ha := aCoef_pos hm
  have h := one_add_aCoef_mul hm
  unfold pMax
  rw [div_lt_one (by linarith)]
  nlinarith

lemma pMax_mem {m : ℕ} (hm : 2 ≤ m) : pMax m ∈ Icc (0 : ℝ) 1 :=
  ⟨(pMax_pos hm).le, (pMax_lt_one hm).le⟩

/-- `b₁(m, p_max(m)) = log₂(1+a_m)`. -/
lemma b1_pMax {m : ℕ} (hm : 2 ≤ m) : b1 m (pMax m) = Real.logb 2 (1 + aCoef m) := by
  have ha := aCoef_pos hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hS : 0 < 1 + aCoef m := by linarith
  rw [b1_eq_h2_add hm]
  have hq : pMax m / m = aCoef m / (1 + aCoef m) := by
    unfold pMax; field_simp
  rw [hq]
  set a := aCoef m
  have hq0 : 0 < a / (1 + a) := by positivity
  have hq1 : a / (1 + a) < 1 := by rw [div_lt_one hS]; linarith
  have h1q : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
  unfold h2
  rw [Real.binEntropy, h1q, Real.logb, Real.logb]
  simp only [Real.log_inv]
  rw [Real.log_div ha.ne' hS.ne', Real.log_div one_ne_zero hS.ne', Real.log_one]
  field_simp
  ring

/-- `b₁(m,·)` is strictly increasing on `[0, p_max(m)]` (for `m ≥ 2`). -/
lemma b1_strictMonoOn {m : ℕ} (hm : 2 ≤ m) : StrictMonoOn (b1 m) (Icc 0 (pMax m)) := by
  have hconc := b1_strictConcaveOn (m := m) (by omega)
  have hP := pMax_mem hm
  have hmax : ∀ x ∈ Icc (0 : ℝ) 1, b1 m x ≤ b1 m (pMax m) := fun x hx => by
    rw [b1_pMax hm]; exact b1_le_log hm hx
  -- first: strict inequality b1 x < b1 pMax for x < pMax
  have hlt : ∀ x ∈ Icc (0 : ℝ) 1, x < pMax m → b1 m x < b1 m (pMax m) := by
    intro x hx hxl
    have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • pMax m ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc 0 1) hx hP (by norm_num) (by norm_num) (by norm_num)
    have h := hconc.2 hx hP hxl.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have h2' := hmax _ hz
    simp only [smul_eq_mul] at h h2'
    linarith
  intro x hx y hy hxy
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hP.2⟩
  have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hP.2⟩
  rcases eq_or_lt_of_le hy.2 with hyP | hyP
  · rw [hyP]; exact hlt x hx1 (hxy.trans_le hy.2)
  -- y = t x + (1-t) pMax with t ∈ (0,1)
  have hden : 0 < pMax m - x := by linarith [hx.2, hxy]
  set t := (pMax m - y) / (pMax m - x) with ht
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by rw [ht, div_lt_one hden]; linarith
  have hyeq : t • x + (1 - t) • pMax m = y := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  have hxP : x ≠ pMax m := by linarith
  have h := hconc.2 hx1 hP hxP ht0 (by linarith : (0 : ℝ) < 1 - t) (by ring)
  rw [hyeq] at h
  simp only [smul_eq_mul] at h
  have := hmax x hx1
  nlinarith

lemma b1_monotoneOn {m : ℕ} (hm : 2 ≤ m) : MonotoneOn (b1 m) (Icc 0 (pMax m)) :=
  (b1_strictMonoOn hm).monotoneOn

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
