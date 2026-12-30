import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.RecursionAnalysis

/-!
# Theorem 2: strict improvement over the D'yachkov–Rykov recursion

`Φ_2^* = R_unw(2) = log₂(5/4)` and `Φ_d^* < R_unw(d)` for every `d ≥ 3`.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set

/-! ### Explicit small values -/

lemma aCoef_two : aCoef 2 = 1 / 4 := by norm_num [aCoef]
lemma aCoef_three : aCoef 3 = 4 / 27 := by norm_num [aCoef]
lemma aCoef_four : aCoef 4 = 27 / 256 := by norm_num [aCoef]
lemma pMax_two : pMax 2 = 2 / 5 := by rw [pMax, aCoef_two]; norm_num
lemma pMax_three : pMax 3 = 12 / 31 := by rw [pMax, aCoef_three]; norm_num
lemma pMax_four : pMax 4 = 108 / 283 := by rw [pMax, aCoef_four]; norm_num

lemma b1_two_max : b1 2 (2 / 5) = logb 2 (5 / 4) := by
  rw [← pMax_two, b1_pMax le_rfl, aCoef_two]; norm_num

lemma logb_five_fourths_pos : 0 < logb 2 (5 / 4 : ℝ) := logb_pos (by norm_num) (by norm_num)

lemma logb_five_fourths_le : logb 2 (5 / 4 : ℝ) ≤ 1 / 3 := by
  rw [logb, div_le_iff₀ log_two_pos']
  have : 3 * log (5 / 4 : ℝ) = log ((5 / 4 : ℝ) ^ 3) := by rw [log_pow]; norm_num
  have h2 : log ((5 / 4 : ℝ) ^ 3) ≤ log 2 := log_le_log (by norm_num) (by norm_num)
  linarith

/-- `h₂(p) ≥ 2p` on `[0, 1/2]` (concavity). -/
lemma h2_ge_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : 2 * p ≤ h2 p := by
  have hc := strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (show 1 - 2 * p + 2 * p = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero] at hc
  have e : 2 * p * (1 / 2 : ℝ) = p := by ring
  rw [e, one_div, binEntropy_two_inv] at hc
  unfold h2
  rw [le_div_iff₀ log_two_pos']
  linarith

/-! ### `d = 2` -/

lemma Runw_bdd (d : ℕ) (C : ℝ) :
    BddAbove ((fun p => min (b1 d p) ((1 - p) * C)) '' Icc 0 1) :=
  ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact (min_le_left _ _).trans (b1_le_one d hp.1)⟩

lemma Runw_two : Runw 2 = logb 2 (5 / 4) := by
  show sSup ((fun p => min (b1 2 p) ((1 - p) * Runw 1)) '' Icc 0 1) = _
  rw [Runw_one]
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have := b1_le_log (m := 2) le_rfl hp
    rw [aCoef_two] at this
    exact (min_le_left _ _).trans (by norm_num at this ⊢; linarith)
  · have hm : (fun p => min (b1 2 p) ((1 - p) * 1)) (2 / 5) = logb 2 (5 / 4) := by
      show min (b1 2 (2 / 5)) ((1 - 2 / 5) * 1) = logb 2 (5 / 4)
      rw [b1_two_max, min_eq_left]
      linarith [logb_five_fourths_le]
    rw [← hm]
    exact le_csSup (Runw_bdd _ _) ⟨2 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩

lemma PhiStar_two : PhiStar 2 = logb 2 (5 / 4) := by
  apply le_antisymm
  · apply PhiStar_le
    intro p hp
    have := b1_le_log (m := 2) le_rfl hp
    rw [aCoef_two] at this
    exact (Phi_le_b1 le_rfl p).trans (by norm_num at this ⊢; linarith)
  · have hval : Phi 2 (2 / 5) = logb 2 (5 / 4) := by
      show min (b1 2 (2 / 5)) ((1 - 2 / 5) * runMax (Phi 1) (2 / 5)) = logb 2 (5 / 4)
      rw [b1_two_max, min_eq_left]
      have h1 := Phi_le_runMax 1 (s := 2 / 5) (t := 2 / 5) (by norm_num) le_rfl
      have h2 := h2_ge_two_mul (p := 2 / 5) (by norm_num) (by norm_num)
      rw [Phi_one] at h1
      rw [Phi_one]
      nlinarith [logb_five_fourths_le]
    rw [← hval]
    exact Phi_le_PhiStar 2 ⟨by norm_num, by norm_num⟩

/-! ### Crossing points and the supremum of `min(b₁, (1-p)C)` -/

lemma crossing_point {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hcross : (1 - pMax d) * C < logb 2 (1 + aCoef d)) :
    ∃ pu ∈ Ioo 0 (pMax d), b1 d pu = (1 - pu) * C := by
  set f : ℝ → ℝ := fun p => b1 d p - (1 - p) * C with hf
  have hcont : ContinuousOn f (Icc 0 (pMax d)) :=
    ((continuous_b1 d).sub ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  have hf0 : f 0 = -C := by simp [hf, b1_zero]
  have hfm : 0 < f (pMax d) := by simp only [hf, b1_pMax hd]; linarith
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f (pMax d)) := ⟨by rw [hf0]; linarith, hfm.le⟩
  obtain ⟨pu, hpu, hfpu⟩ := intermediate_value_Icc (pMax_pos hd).le hcont hmem
  refine ⟨pu, ⟨?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hpu.1 with h | h
    · subst h; rw [hf0] at hfpu; linarith
    · exact h
  · rcases eq_or_lt_of_le hpu.2 with h | h
    · rw [h] at hfpu; linarith
    · exact h
  · simp only [hf] at hfpu; linarith

lemma sSup_min_eq {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) {pu : ℝ}
    (hpu : pu ∈ Ioo 0 (pMax d)) (heq : b1 d pu = (1 - pu) * C) :
    sSup ((fun p => min (b1 d p) ((1 - p) * C)) '' Icc 0 1) = b1 d pu := by
  have hpm1 := pMax_lt_one hd
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases le_total p pu with h | h
    · exact (min_le_left _ _).trans
        (b1_monotoneOn hd ⟨hp.1, h.trans hpu.2.le⟩ ⟨hpu.1.le, hpu.2.le⟩ h)
    · refine (min_le_right _ _).trans ?_
      rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) hC
  · have : (fun p => min (b1 d p) ((1 - p) * C)) pu = b1 d pu := by
      show min (b1 d pu) ((1 - pu) * C) = b1 d pu
      rw [heq, min_self]
    rw [← this]
    exact le_csSup (Runw_bdd _ _) ⟨pu, ⟨hpu.1.le, by linarith [hpu.2]⟩, rfl⟩

/-- Generic strictness step: if the recursive branch is strictly below the crossing value
on `[p_u, 1]`, then `Φ_d^* < b₁(d, p_u)`. -/
lemma PhiStar_lt_of {d : ℕ} (hd : 3 ≤ d) {C pu : ℝ} (hpu : pu ∈ Ioo 0 (pMax d))
    (heq : b1 d pu = (1 - pu) * C)
    (hψ : ∀ p ∈ Icc pu 1, (1 - p) * runMax (Phi (d - 1)) p < (1 - pu) * C) :
    PhiStar d < b1 d pu := by
  obtain ⟨p, hp, hpeq⟩ := exists_eq_PhiStar d
  rw [← hpeq]
  rcases lt_or_ge p pu with h | h
  · exact (Phi_le_b1 (by omega) p).trans_lt
      (b1_strictMonoOn (by omega) ⟨hp.1, h.le.trans hpu.2.le⟩ ⟨hpu.1.le, hpu.2.le⟩ h)
  · rw [heq]; exact (Phi_le_rec (by omega) p).trans_lt (hψ p ⟨h, hp.2⟩)

/-! ### The crossing inequality (13) -/

lemma mul_logb_le {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    t * logb 2 (1 + u) ≤ logb 2 (1 + t * u) := by
  have h := rpow_one_add_le_one_add_mul_self (s := u) (by linarith) ht0 ht1
  have hpos : 0 < (1 + u) ^ t := rpow_pos_of_pos (by linarith) t
  have hl := log_le_log hpos h
  rw [log_rpow (by linarith)] at hl
  unfold logb
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hl log_two_pos'.le

lemma aCoef_succ (j : ℕ) : aCoef (j + 1) = (j : ℝ) ^ j / ((j : ℝ) + 1) ^ (j + 1) := by
  unfold aCoef; push_cast; simp

lemma pow_aux1 (x z : ℝ) (j : ℕ) : x ^ j * z ^ (j + 1 + 1) = (x * z) ^ j * z ^ 2 := by
  rw [mul_pow]; ring

lemma pow_aux2 (y a b : ℝ) (j : ℕ) :
    (y ^ 2 * a) ^ j * (y * b) ^ 2 = (a ^ j * b ^ 2) * (y ^ (j + 1) * y ^ (j + 1)) := by
  rw [mul_pow, mul_pow, ← pow_mul]; ring

/-- Exponential-type bounds for `n ≥ 5` (written `n = j + 2`, `j ≥ 3`):
`a_{n-1} ≤ (16/11) a_n`. -/
lemma aCoef_ratio {j : ℕ} (hj : 3 ≤ j) : aCoef (j + 1) ≤ 16 / 11 * aCoef (j + 2) := by
  rw [aCoef_succ, show j + 2 = (j + 1) + 1 from rfl, aCoef_succ]
  push_cast
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
  set x : ℝ := (j : ℝ) with hx
  have h1 : (0 : ℝ) < x + 1 := by linarith
  have h2 : (0 : ℝ) < x + 1 + 1 := by linarith
  -- reduce to `x^x (x+2)^(x+2) ≤ (16/11) (x+1)^(2x+2)`
  rw [div_le_iff₀ (pow_pos h1 _)]
  have hre : 16 / 11 * ((x + 1) ^ (j + 1) / (x + 1 + 1) ^ (j + 1 + 1)) * (x + 1) ^ (j + 1) =
      (16 / 11 * (x + 1) ^ (j + 1) * (x + 1) ^ (j + 1)) / (x + 1 + 1) ^ (j + 1 + 1) := by ring
  rw [hre, le_div_iff₀ (pow_pos h2 _)]
  set q : ℝ := 1 / (x + 1) with hq
  have hq0 : 0 < q := by positivity
  -- `x (x+2) = (x+1)^2 (1 - q^2)` and `x + 2 = (x+1)(1+q)`
  have e1 : x * (x + 1 + 1) = (x + 1) ^ 2 * (1 + -q ^ 2) := by rw [hq]; field_simp; try ring
  have e2 : x + 1 + 1 = (x + 1) * (1 + q) := by rw [hq]; field_simp; try ring
  have hA : (1 + -q ^ 2) ^ j ≤ exp (-q ^ 2) ^ j :=
    pow_le_pow_left₀ (by nlinarith [show q ≤ 1 / 4 by rw [hq, div_le_div_iff₀ h1 (by norm_num)]; linarith])
      (by linarith [add_one_le_exp (-q ^ 2)]) j
  have hB : (1 + q) ^ 2 ≤ exp q ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp q]) 2
  have hexp : exp (-q ^ 2) ^ j * exp q ^ 2 ≤ 16 / 11 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    have hle : (j : ℝ) * -q ^ 2 + (2 : ℕ) * q ≤ 5 / 16 := by
      rw [← hx, hq]; push_cast
      rw [div_pow, one_pow]
      have : x * -(1 / (x + 1) ^ 2) + 2 * (1 / (x + 1)) = (x + 2) / (x + 1) ^ 2 := by
        field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    have h516 : exp (5 / 16 : ℝ) ≤ 16 / 11 := by
      have := add_one_le_exp (-(5 / 16 : ℝ))
      have hpos := exp_pos (5 / 16 : ℝ)
      have hmul : exp (-(5 / 16 : ℝ)) * exp (5 / 16) = 1 := by rw [← exp_add]; simp
      nlinarith
    exact (exp_le_exp.mpr hle).trans h516
  -- assemble
  have key : x ^ j * (x + 1 + 1) ^ (j + 1 + 1) =
      ((1 + -q ^ 2) ^ j * (1 + q) ^ 2) * (((x + 1) ^ (j + 1)) * ((x + 1) ^ (j + 1))) := by
    calc x ^ j * (x + 1 + 1) ^ (j + 1 + 1) = (x * (x + 1 + 1)) ^ j * (x + 1 + 1) ^ 2 :=
          pow_aux1 x (x + 1 + 1) j
      _ = ((x + 1) ^ 2 * (1 + -q ^ 2)) ^ j * ((x + 1) * (1 + q)) ^ 2 := by rw [e1, ← e2]
      _ = _ := pow_aux2 (x + 1) (1 + -q ^ 2) (1 + q) j
  rw [key]
  have hP : 0 ≤ ((x + 1) ^ (j + 1)) * ((x + 1) ^ (j + 1)) := by positivity
  have hAB : (1 + -q ^ 2) ^ j * (1 + q) ^ 2 ≤ 16 / 11 := by
    have h0 : 0 ≤ (1 + -q ^ 2) ^ j := pow_nonneg (by
      nlinarith [show q ≤ 1 / 4 by rw [hq, div_le_div_iff₀ h1 (by norm_num)]; linarith]) _
    calc (1 + -q ^ 2) ^ j * (1 + q) ^ 2 ≤ exp (-q ^ 2) ^ j * exp q ^ 2 :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ ≤ 16 / 11 := hexp
  calc ((1 + -q ^ 2) ^ j * (1 + q) ^ 2) * (((x + 1) ^ (j + 1)) * ((x + 1) ^ (j + 1)))
      ≤ 16 / 11 * (((x + 1) ^ (j + 1)) * ((x + 1) ^ (j + 1))) := mul_le_mul_of_nonneg_right hAB hP
    _ = 16 / 11 * (x + 1) ^ (j + 1) * (x + 1) ^ (j + 1) := by ring

/-- `p_max(n) > 5/16` for `n = j + 2 ≥ 5`. -/
lemma pMax_gt {j : ℕ} (hj : 3 ≤ j) : 5 / 16 < pMax (j + 2) := by
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  -- `A = n a_n = ((j+1)/(j+2))^{j+1}`
  set A : ℝ := ((j + 2 : ℕ) : ℝ) * aCoef (j + 2) with hAdef
  have hA : A * ((j : ℝ) + 1 + 1) ^ (j + 1) = ((j : ℝ) + 1) ^ (j + 1) := by
    rw [hAdef, show j + 2 = (j + 1) + 1 from rfl, aCoef_succ]; push_cast
    rw [pow_succ]; field_simp; ring
  set r : ℝ := 1 / ((j : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have e : (j : ℝ) + 1 + 1 = ((j : ℝ) + 1) * (1 + r) := by rw [hr]; field_simp
  rw [e, mul_pow] at hA
  have hP : 0 < ((j : ℝ) + 1) ^ (j + 1) := pow_pos h1 _
  have hA' : A * (1 + r) ^ (j + 1) = 1 := by
    have := hA; field_simp at this ⊢; nlinarith [this]
  -- upper bound on `(1+r)^{j+1}` : `≤ e`
  have hup : (1 + r) ^ (j + 1) ≤ exp 1 := by
    calc (1 + r) ^ (j + 1) ≤ exp r ^ (j + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp r]) _
      _ = exp 1 := by
          rw [← exp_nat_mul]; congr 1; rw [hr]; push_cast; field_simp
  -- lower bound `(1+r)^{j+1} ≥ 2`
  have hlow : 2 ≤ (1 + r) ^ (j + 1) := by
    have := one_add_mul_le_pow (a := r) (by linarith) (j + 1)
    have e2 : ((j + 1 : ℕ) : ℝ) * r = 1 := by rw [hr]; push_cast; field_simp
    linarith
  have hApos : 0 < A := by
    by_contra hneg; push_neg at hneg
    have : A * (1 + r) ^ (j + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  have hAe : 1 / exp 1 ≤ A := by
    rw [div_le_iff₀ (exp_pos 1)]
    calc (1 : ℝ) = A * (1 + r) ^ (j + 1) := hA'.symm
      _ ≤ A * exp 1 := mul_le_mul_of_nonneg_left hup hApos.le
  have hAhalf : A ≤ 1 / 2 := by nlinarith
  -- `a_n = A / n ≤ 1/10`
  have hn5 : (5 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
  have ha : aCoef (j + 2) = A / ((j + 2 : ℕ) : ℝ) := by
    rw [hAdef]; field_simp
  have ha0 : 0 < aCoef (j + 2) := aCoef_pos (by omega)
  have ha10 : aCoef (j + 2) ≤ 1 / 10 := by
    rw [ha, div_le_iff₀ (by linarith)]; nlinarith
  have hpm : pMax (j + 2) = A / (1 + aCoef (j + 2)) := by
    unfold pMax; rw [hAdef]
  rw [hpm, lt_div_iff₀ (by linarith)]
  have he := exp_one_lt_d9
  have hinv : 1 / exp 1 > 0.36 := by
    rw [gt_iff_lt, lt_div_iff₀ (exp_pos 1)]; norm_num at he ⊢; linarith
  nlinarith

/-- The crossing inequality `(1 - p_max(d)) log₂(1+a_{d-1}) < log₂(1+a_d)` for `d ≥ 3`. -/
lemma crossing_log {d : ℕ} (hd : 3 ≤ d) :
    (1 - pMax d) * logb 2 (1 + aCoef (d - 1)) < logb 2 (1 + aCoef d) := by
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with rfl | rfl | h5
  · -- `5^19 · 27^31 < 4^19 · 31^31`
    rw [pMax_three, show (3 - 1 : ℕ) = 2 from rfl, aCoef_two, aCoef_three]
    unfold logb
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right log_two_pos']
    have h1 : (1 - 12 / 31 : ℝ) * log (1 + 1 / 4) = log ((5 / 4 : ℝ) ^ 19) / 31 := by
      rw [log_pow]; norm_num; ring
    have h2 : log (1 + 4 / 27 : ℝ) = log ((31 / 27 : ℝ) ^ 31) / 31 := by
      rw [log_pow]; norm_num
    rw [h1, h2, div_lt_div_iff_of_pos_right (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  · -- concavity and `(175/283)(4/27) < 27/256`
    rw [show (4 - 1 : ℕ) = 3 from rfl, pMax_four, aCoef_three, aCoef_four]
    refine (mul_logb_le (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
    exact logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
    have hj : 3 ≤ j := by omega
    rw [show j + 2 - 1 = j + 1 from rfl]
    have hpm := pMax_gt hj
    have hpm1 := pMax_lt_one (m := j + 2) (by omega)
    have ha := aCoef_ratio hj
    have ha0 : 0 < aCoef (j + 1) := aCoef_pos (by omega)
    have ha0' : 0 < aCoef (j + 2) := aCoef_pos (by omega)
    refine (mul_logb_le (by linarith) (by linarith) ha0.le).trans_lt ?_
    apply logb_lt_logb (by norm_num) (by nlinarith)
    nlinarith

/-! ### Theorem 2 -/

lemma Runw_le_log {d : ℕ} (hd : 2 ≤ d) : Runw d ≤ logb 2 (1 + aCoef d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [Runw_succ (by omega)]
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (min_le_left _ _).trans (b1_le_log hd hp)

/-- Inductive statement: for `d ≥ 3`, `Φ_d^* < R_unw(d)` and `R_unw(d) > 0`. -/
theorem strict_aux (d : ℕ) (hd : 3 ≤ d) : PhiStar d < Runw d ∧ 0 < Runw d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hC := logb_five_fourths_pos
    have hcross : (1 - pMax 3) * Runw 2 < logb 2 (1 + aCoef 3) := by
      have h := crossing_log (d := 3) le_rfl
      rw [show (3 - 1 : ℕ) = 2 from rfl, aCoef_two] at h
      have e : logb 2 (5 / 4 : ℝ) = logb 2 (1 + 1 / 4) := by norm_num
      rw [Runw_two, e]; exact h
    obtain ⟨pu, hpu, heq⟩ := crossing_point (d := 3) (by norm_num) (by rw [Runw_two]; exact hC) hcross
    have hR3 : Runw 3 = b1 3 pu := by
      show sSup ((fun p => min (b1 3 p) ((1 - p) * Runw 2)) '' Icc 0 1) = _
      exact sSup_min_eq (by norm_num) (by rw [Runw_two]; exact hC.le) hpu heq
    have hpm3 := pMax_three
    have hpu1 : pu < 1 := hpu.2.trans (pMax_lt_one (by norm_num))
    refine ⟨?_, ?_⟩
    · rw [hR3]
      apply PhiStar_lt_of le_rfl hpu heq
      intro p hp
      rw [show 3 - 1 = 2 from rfl, Runw_two]
      rcases eq_or_lt_of_le hp.1 with h | h
      · -- `p = p_u`: `Ψ₂(p_u) ≤ b₁(2, p_u) < b₁(2, 2/5)`
        subst h
        apply mul_lt_mul_of_pos_left _ (by linarith)
        obtain ⟨s, hs, hseq⟩ := exists_eq_runMax (continuous_Phi 2)
          (fun _ h => Phi_le_one 2 h) hpu.1.le
        rw [← hseq]
        have hpu25 : pu < 2 / 5 := by rw [hpm3] at hpu; linarith [hpu.2]
        calc Phi 2 s ≤ b1 2 s := Phi_le_b1 le_rfl s
          _ ≤ b1 2 pu := b1_monotoneOn le_rfl ⟨hs.1, by rw [pMax_two]; linarith [hs.2]⟩
              ⟨hpu.1.le, by rw [pMax_two]; linarith⟩ hs.2
          _ < b1 2 (2 / 5) := b1_strictMonoOn le_rfl ⟨hpu.1.le, by rw [pMax_two]; linarith⟩
              ⟨by norm_num, by rw [pMax_two]⟩ hpu25
          _ = logb 2 (5 / 4) := b1_two_max
      · -- `p > p_u`: `Ψ₂(p) ≤ Φ₂^* = R_unw(2)`
        have hrm : runMax (Phi 2) p ≤ logb 2 (5 / 4) := by
          rw [← PhiStar_two]
          exact runMax_le (hpu.1.le.trans hp.1) (fun s hs => Phi_le_PhiStar 2 ⟨hs.1, hs.2.trans hp.2⟩)
        have hrm0 := runMax_Phi_nonneg 2 (hpu.1.le.trans hp.1)
        calc (1 - p) * runMax (Phi 2) p ≤ (1 - p) * logb 2 (5 / 4) :=
              mul_le_mul_of_nonneg_left hrm (by linarith [hp.2])
          _ < (1 - pu) * logb 2 (5 / 4) := mul_lt_mul_of_pos_right (by linarith) hC
    · rw [hR3]
      have := b1_strictMonoOn (m := 3) (by norm_num) ⟨le_rfl, (pMax_pos (by norm_num)).le⟩
        ⟨hpu.1.le, hpu.2.le⟩ hpu.1
      rwa [b1_zero] at this
  | succ d hd IH =>
    obtain ⟨hlt, hC⟩ := IH
    have hcross : (1 - pMax (d + 1)) * Runw d < logb 2 (1 + aCoef (d + 1)) := by
      have h1 := crossing_log (d := d + 1) (by omega)
      rw [show d + 1 - 1 = d from rfl] at h1
      have hpm1 := pMax_lt_one (m := d + 1) (by omega)
      have h2 := Runw_le_log (d := d) (by omega)
      calc (1 - pMax (d + 1)) * Runw d ≤ (1 - pMax (d + 1)) * logb 2 (1 + aCoef d) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ < _ := h1
    obtain ⟨pu, hpu, heq⟩ := crossing_point (d := d + 1) (by omega) hC hcross
    have hR : Runw (d + 1) = b1 (d + 1) pu := by
      rw [Runw_succ (by omega)]
      exact sSup_min_eq (by omega) hC.le hpu heq
    have hpu1 : pu < 1 := hpu.2.trans (pMax_lt_one (by omega))
    refine ⟨?_, ?_⟩
    · rw [hR]
      apply PhiStar_lt_of (by omega) hpu heq
      intro p hp
      rw [show d + 1 - 1 = d from rfl]
      have hp0 : 0 ≤ p := hpu.1.le.trans hp.1
      have hrm : runMax (Phi d) p ≤ PhiStar d :=
        runMax_le hp0 (fun s hs => Phi_le_PhiStar d ⟨hs.1, hs.2.trans hp.2⟩)
      have hS0 := PhiStar_nonneg d
      calc (1 - p) * runMax (Phi d) p ≤ (1 - p) * PhiStar d :=
            mul_le_mul_of_nonneg_left hrm (by linarith [hp.2])
        _ ≤ (1 - pu) * PhiStar d := mul_le_mul_of_nonneg_right (by linarith [hp.1]) hS0
        _ < (1 - pu) * Runw d := mul_lt_mul_of_pos_left hlt (by linarith)
    · rw [hR]
      have := b1_strictMonoOn (m := d + 1) (by omega) ⟨le_rfl, (pMax_pos (by omega)).le⟩
        ⟨hpu.1.le, hpu.2.le⟩ hpu.1
      rwa [b1_zero] at this

/-- **Theorem 2.** `Φ_2^* = R_unw(2) = log₂(5/4)`, and `Φ_d^* < R_unw(d)` for all `d ≥ 3`. -/
theorem strict_improvement :
    (PhiStar 2 = Runw 2 ∧ Runw 2 = logb 2 (5 / 4)) ∧ ∀ d : ℕ, 3 ≤ d → PhiStar d < Runw d :=
  ⟨⟨PhiStar_two.trans Runw_two.symm, Runw_two⟩, fun d hd => (strict_aux d hd).1⟩

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
