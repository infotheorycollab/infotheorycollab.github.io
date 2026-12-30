import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Clip

/-! Lemma 4: the clipped log-odds shift, clipped odds, and the centered perturbations. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Set Real

/-- The clipped log-odds shift `h = min(L₊, max(L₋, ℓ(x) - ℓ(q)))`. -/
noncomputable def clippedShift (q x : ℝ) : ℝ :=
  min (clipUpper q) (max (clipLower q) (logOdds x - logOdds q))

/-- The clipped odds `r = exp (ℓ(q) + h)`. -/
noncomputable def clippedOdds (q x : ℝ) : ℝ := exp (logOdds q + clippedShift q x)

/-- The clipped probability `y = r / (1 + r)`. -/
noncomputable def clippedProb (q x : ℝ) : ℝ := clippedOdds q x / (1 + clippedOdds q x)

/-- The centered odds `u = r - q/(1-q)`. -/
noncomputable def oddsShift (q x : ℝ) : ℝ := clippedOdds q x - q / (1 - q)

/-- The centered inverse odds `v = 1/r - (1-q)/q`. -/
noncomputable def invOddsShift (q x : ℝ) : ℝ := 1 / clippedOdds q x - 1 / (q / (1 - q))

section
variable {q x : ℝ}

theorem clipUpper_pos (hq : 0 < q) (hhalf : q ≤ 1 / 2) : 0 < clipUpper q := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hL : 0 < log (1 / q) := log_pos ((one_lt_div hq).mpr hq'.2)
  exact mul_pos (by linarith [one_le_dictatorConstant hq']) (div_pos hL (by linarith))

theorem clipLower_neg (hq : 0 < q) (hhalf : q ≤ 1 / 2) : clipLower q < 0 := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hL : 0 < -log (1 - q) := neg_pos.mpr (log_neg (by linarith) (by linarith))
  exact neg_neg_of_pos (mul_pos (by linarith [one_le_dictatorConstant hq']) (div_pos hL hq))

theorem clippedShift_between (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    (0 ≤ logOdds x - logOdds q → 0 ≤ clippedShift q x ∧ clippedShift q x ≤ logOdds x - logOdds q) ∧
    (logOdds x - logOdds q ≤ 0 → logOdds x - logOdds q ≤ clippedShift q x ∧ clippedShift q x ≤ 0) := by
  have hu := clipUpper_pos hq hhalf
  have hl := clipLower_neg hq hhalf
  unfold clippedShift
  constructor <;> intro h
  · rw [max_eq_right (hl.le.trans h)]
    exact ⟨le_min hu.le h, min_le_right _ _⟩
  · have : max (clipLower q) (logOdds x - logOdds q) ≤ 0 := max_le hl.le h
    rw [min_eq_right (this.trans hu.le)]
    exact ⟨le_max_right _ _, this⟩

theorem logOdds_strictMono (hx : x ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    logOdds x ≤ logOdds y ↔ x ≤ y := by
  rw [← sigmoid_le_iff, sigmoid_logOdds hx, sigmoid_logOdds hy]

/-- Lemma 4(a). -/
theorem clippedShift_energy (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant q * binaryKL x q ≤ (x - q) * clippedShift q x := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hc := one_le_dictatorConstant hq'
  have hu := clipUpper_pos hq hhalf
  have hl := clipLower_neg hq hhalf
  by_cases h1 : logOdds x - logOdds q < clipLower q
  · have hxq : x < q := by
      by_contra h
      have := (logOdds_strictMono hq' hx).mpr (not_lt.mp h)
      linarith
    have hs : clippedShift q x = clipLower q := by
      rw [clippedShift, max_eq_left h1.le, min_eq_right (hl.le.trans hu.le)]
    have hsec := mul_log_div_le_secant (p := 1 - q) (y := 1 - x) (one_sub_mem hq')
      ⟨by linarith, by linarith [hx.1]⟩
    have h0 : x * log (x / q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1.le
      (log_nonpos (div_nonneg hx.1.le hq.le) ((div_le_one hq).mpr hxq.le))
    have hd : binaryKL x q ≤ (q - x) / q * (-log (1 - q)) := by
      unfold binaryKL
      rw [sub_sub_cancel, one_div, log_inv, show 1 - x - (1 - q) = q - x by ring] at hsec
      linarith
    rw [hs, clipLower]
    calc _ ≤ dictatorConstant q * ((q - x) / q * (-log (1 - q))) :=
          mul_le_mul_of_nonneg_left hd (by linarith)
      _ = _ := by ring
  by_cases h2 : clipUpper q < logOdds x - logOdds q
  · have hxq : q < x := by
      by_contra h
      have := (logOdds_strictMono hx hq').mpr (not_lt.mp h)
      linarith
    have hs : clippedShift q x = clipUpper q := by
      rw [clippedShift, max_eq_right (not_lt.mp h1), min_eq_left h2.le]
    have hsec := mul_log_div_le_secant (p := q) (y := x) hq' ⟨hxq.le, hx.2.le⟩
    have h0 : (1 - x) * log ((1 - x) / (1 - q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2])
        (log_nonpos (div_nonneg (by linarith [hx.2]) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith)))
    have hd : binaryKL x q ≤ (x - q) / (1 - q) * log (1 / q) := by
      unfold binaryKL; linarith
    rw [hs, clipUpper]
    calc _ ≤ dictatorConstant q * ((x - q) / (1 - q) * log (1 / q)) :=
          mul_le_mul_of_nonneg_left hd (by linarith)
      _ = _ := by ring
  · have hs : clippedShift q x = logOdds x - logOdds q := by
      rw [clippedShift, max_eq_right (not_lt.mp h1), min_eq_right (not_lt.mp h2)]
    rw [hs]
    exact dictatorConstant_mul_le hx hq'

theorem clippedOdds_pos : 0 < clippedOdds q x := exp_pos _

theorem clippedProb_eq_sigmoid : clippedProb q x = sigmoid (logOdds q + clippedShift q x) := by
  have h : 0 < exp (logOdds q + clippedShift q x) := exp_pos _
  rw [clippedProb, clippedOdds, sigmoid_def, exp_neg]
  field_simp
  ring

theorem exp_logOdds (hq : q ∈ Ioo (0 : ℝ) 1) : exp (logOdds q) = q / (1 - q) :=
  exp_log (div_pos hq.1 (sub_pos.mpr hq.2))

/-- Lemma 4(b), odds bounds. -/
theorem clippedOdds_bounds (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    q / 16 < q / (16 * (1 - q)) ∧ q / (16 * (1 - q)) ≤ clippedOdds q x ∧ clippedOdds q x ≤ 16 := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have h16 : exp (4 * log 2) = 16 := by
    rw [show (4 : ℝ) * log 2 = ((4 : ℕ) : ℝ) * log 2 by norm_num, exp_nat_mul,
      exp_log (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · apply div_lt_div_of_pos_left hq (by linarith) (by linarith)
  · have hl : -(4 * log 2) ≤ clippedShift q x := by
      have h1 : clipLower q ≤ clippedShift q x :=
        le_min ((clipLower_neg hq hhalf).le.trans (clipUpper_pos hq hhalf).le) (le_max_left _ _)
      have h2 := neg_log_one_sub_le hq hhalf
      have h3 : -log (1 - q) / q ≤ 2 * log 2 := by rw [div_le_iff₀ hq]; linarith
      have h4 := dictatorConstant_le_two hq'
      have h5 : 0 ≤ -log (1 - q) / q :=
        div_nonneg (neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))) hq.le
      have h6 : dictatorConstant q * (-log (1 - q) / q) ≤ 2 * (2 * log 2) :=
        mul_le_mul h4 h3 h5 (by norm_num)
      unfold clipLower at h1
      linarith
    calc q / (16 * (1 - q)) = exp (logOdds q) * exp (-(4 * log 2)) := by
          rw [exp_logOdds hq', exp_neg, h16]
          have : (1 - q) ≠ 0 := by linarith
          field_simp
      _ ≤ clippedOdds q x := by
          rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  · rw [← h16]
    refine exp_le_exp.mpr ((add_le_add le_rfl (min_le_left _ _)).trans
      (logOdds_add_clipUpper_le hq hhalf))

/-- Lemma 4(b): `y` lies between `q` and `x`. -/
theorem clippedProb_between (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    min q x ≤ clippedProb q x ∧ clippedProb q x ≤ max q x := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have h := clippedShift_between (x := x) hq hhalf
  rw [clippedProb_eq_sigmoid]
  have hqs := sigmoid_logOdds hq'
  have hxs := sigmoid_logOdds hx
  rcases le_total 0 (logOdds x - logOdds q) with h0 | h0
  · have h1 := h.1 h0
    exact ⟨(min_le_left _ _).trans (by
        conv_lhs => rw [← hqs]
        exact sigmoid_le (by linarith)), le_trans (by
        conv_rhs => rw [← hxs]
        exact sigmoid_le (by linarith)) (le_max_right _ _)⟩
  · have h1 := h.2 h0
    exact ⟨(min_le_right _ _).trans (by
        conv_lhs => rw [← hxs]
        exact sigmoid_le (by linarith)), le_trans (by
        conv_rhs => rw [← hqs]
        exact sigmoid_le (by linarith)) (le_max_left _ _)⟩

/-- Lemma 4(b), probability bounds. -/
theorem clippedProb_bounds (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    q / 16 < clippedProb q x ∧ clippedProb q x ≤ 16 / 17 := by
  obtain ⟨_, h1, h2⟩ := clippedOdds_bounds (x := x) hq hhalf
  have hr := clippedOdds_pos (q := q) (x := x)
  constructor
  · have h3 : q / (16 * (1 - q)) * (16 * (1 - q)) = q :=
      div_mul_cancel₀ q (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * (1 - q) by linarith)
    rw [h3] at h4
    rw [clippedProb, lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [clippedProb, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem abs_clippedProb_sub_le (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |clippedProb q x - q| ≤ |x - q| := by
  obtain ⟨h1, h2⟩ := clippedProb_between hq hhalf hx
  rcases le_total q x with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem clippedOdds_eq : clippedOdds q x = clippedProb q x / (1 - clippedProb q x) := by
  have h : 0 < 1 + clippedOdds q x := by linarith [clippedOdds_pos (q := q) (x := x)]
  rw [clippedProb]
  field_simp
  ring

/-- Lemma 4(c), first bound. -/
theorem abs_oddsShift_le (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |oddsShift q x| ≤ 34 * |x - q| := by
  have h1 := (clippedProb_bounds (x := x) hq hhalf).2
  have h2 := abs_clippedProb_sub_le hq hhalf hx
  have hy : 0 < 1 - clippedProb q x := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have e : oddsShift q x = (clippedProb q x - q) / ((1 - clippedProb q x) * (1 - q)) := by
    rw [oddsShift, clippedOdds_eq]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hy hq1), div_le_iff₀ (mul_pos hy hq1)]
  have h3 : 1 / 34 ≤ (1 - clippedProb q x) * (1 - q) := by nlinarith
  nlinarith [abs_nonneg (x - q)]

theorem abs_invOddsShift (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    |invOddsShift q x| = |clippedProb q x - q| / (q * clippedProb q x) := by
  have h1 := clippedProb_bounds (x := x) hq hhalf
  have hy0 : 0 < clippedProb q x := by linarith
  have hy : 0 < 1 - clippedProb q x := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have e : invOddsShift q x = -((clippedProb q x - q) / (q * clippedProb q x)) := by
    rw [invOddsShift, clippedOdds_eq]
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (mul_pos hq hy0)]

/-- The clipped probability never falls below half of `x` when `x > q`. -/
theorem half_le_clippedProb (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hqx : q < x) : x / 2 ≤ clippedProb q x := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have h0 : 0 ≤ logOdds x - logOdds q := sub_nonneg.mpr ((logOdds_strictMono hq' hx).mpr hqx.le)
  have hs : clippedShift q x = min (clipUpper q) (logOdds x - logOdds q) := by
    rw [clippedShift, max_eq_right ((clipLower_neg hq hhalf).le.trans h0)]
  rw [clippedProb_eq_sigmoid, hs]
  rcases min_choice (clipUpper q) (logOdds x - logOdds q) with h | h <;> rw [h]
  · have hL : 0 < log (1 / q) := log_pos ((one_lt_div hq).mpr hq'.2)
    have h1 : log (1 / q) ≤ clipUpper q := by
      have h2 : log (1 / q) ≤ log (1 / q) / (1 - q) :=
        (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      have h3 := mul_le_mul (one_le_dictatorConstant hq') h2 hL.le
        (by linarith [one_le_dictatorConstant hq'])
      rwa [one_mul] at h3
    have h2 : 0 < logOdds q + clipUpper q := by
      rw [logOdds_eq hq']
      have h4 : log (1 - q) < 0 := log_neg (by linarith) (by linarith)
      have h5 : log (1 / q) = -log q := by rw [one_div, log_inv]
      linarith
    have := sigmoid_lt h2
    rw [sigmoid_zero] at this
    linarith [hx.2]
  · rw [add_sub_cancel, sigmoid_logOdds hx]
    linarith [hx.1]

/-- Lemma 4(c), second bound, with `s = x (1-x)`. -/
theorem mul_abs_invOddsShift_le (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) * |invOddsShift q x| ≤ 2 * |x - q| / q := by
  have hy0 : 0 < clippedProb q x := by linarith [(clippedProb_bounds (x := x) hq hhalf).1]
  have h2 := abs_clippedProb_sub_le hq hhalf hx
  have hxy : x ≤ 2 * clippedProb q x := by
    rcases le_or_gt x q with h | h
    · have := (clippedProb_between hq hhalf hx).1
      rw [min_eq_right h] at this
      linarith
    · linarith [half_le_clippedProb hq hhalf hx h]
  rw [abs_invOddsShift hq hhalf, mul_div_assoc', div_le_div_iff₀ (mul_pos hq hy0) hq]
  have h3 : x * (1 - x) ≤ 2 * clippedProb q x := by nlinarith [hx.1, hx.2]
  have h4 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
  have h5 := mul_le_mul h3 h2 (abs_nonneg _) (by linarith)
  nlinarith

/-- Lemma 4(c), third bound, with `s = x (1-x)`. -/
theorem mul_sq_invOddsShift_le (hq : 0 < q) (hhalf : q ≤ 1 / 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) * invOddsShift q x ^ 2 ≤ 32 * binaryKL x q / q ^ 2 := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hy16 := (clippedProb_bounds (x := x) hq hhalf).1
  set y := clippedProb q x with hydef
  have hy0 : 0 < y := by linarith
  have h2 := sq_le_sq.mpr (abs_clippedProb_sub_le hq hhalf hx)
  have hkl := (binaryKL_quadratic_lower hx hq').2
  have hkl0 := binaryKL_nonneg' hx hq'
  have hs : x * (1 - x) ≤ x := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
  have e : invOddsShift q x ^ 2 = (y - q) ^ 2 / (q * y) ^ 2 := by
    rw [← sq_abs, abs_invOddsShift hq hhalf, div_pow, sq_abs]
  rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
  -- it suffices to bound `x (x-q)² ≤ 32 d y²`
  suffices h : x * (x - q) ^ 2 ≤ 32 * binaryKL x q * y ^ 2 by
    have h3 : x * (1 - x) * (y - q) ^ 2 ≤ x * (x - q) ^ 2 :=
      mul_le_mul hs h2 (sq_nonneg _) hx.1.le
    nlinarith [mul_le_mul_of_nonneg_right (h3.trans h) (sq_nonneg q)]
  rcases le_or_gt x q with h | h
  · have hyx : x ≤ y := by
      have := (clippedProb_between hq hhalf hx).1
      rwa [min_eq_right h] at this
    rw [max_eq_right h, div_le_iff₀ (by linarith)] at hkl
    have h5 : 2 * q ≤ 32 * y := by linarith
    calc x * (x - q) ^ 2 ≤ y * (binaryKL x q * (2 * q)) :=
          mul_le_mul hyx hkl (sq_nonneg _) hy0.le
      _ ≤ y * (binaryKL x q * (32 * y)) := by gcongr
      _ = _ := by ring
  · have hyx := half_le_clippedProb hq hhalf hx h
    rw [max_eq_left h.le, div_le_iff₀ (by linarith [hx.1])] at hkl
    have h5 : x ≤ 2 * y := by linarith
    calc x * (x - q) ^ 2 ≤ (2 * y) * (binaryKL x q * (2 * (2 * y))) := by
          apply mul_le_mul h5 _ (sq_nonneg _) (by linarith)
          exact hkl.trans (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg hkl0 (sq_nonneg y)]

end

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
