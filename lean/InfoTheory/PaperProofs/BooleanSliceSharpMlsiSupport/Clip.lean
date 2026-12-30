import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.ConstBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lemma 7 (the global clip bound) and Lemma 4 (explicit clipping bounds). -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Set Real

/-- Secant bound for `y ↦ y log (y/p)` between `p` and `1`. -/
theorem mul_log_div_le_secant {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc p 1) :
    y * log (y / p) ≤ (y - p) / (1 - p) * log (1 / p) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hy0 : 0 < y := hp.1.trans_le hy.1
  have h := convexOn_mul_log.2 (show p ∈ Ici (0 : ℝ) from hp.1.le)
    (show (1 : ℝ) ∈ Ici (0 : ℝ) by norm_num)
    (div_nonneg (sub_nonneg.mpr hy.2) hp1.le) (div_nonneg (sub_nonneg.mpr hy.1) hp1.le)
    (show (1 - y) / (1 - p) + (y - p) / (1 - p) = 1 by field_simp; ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at h
  have e : (1 - y) / (1 - p) * p + (y - p) / (1 - p) = y := by field_simp; ring
  rw [e] at h
  rw [log_div hy0.ne' hp.1.ne', one_div, log_inv, mul_sub]
  have e2 : (1 - y) / (1 - p) * p = y - (y - p) / (1 - p) := by linarith
  calc y * log y - y * log p ≤ (1 - y) / (1 - p) * (p * log p) - y * log p := by linarith
    _ = ((1 - y) / (1 - p) * p) * log p - y * log p := by ring
    _ = _ := by rw [e2]; ring

theorem neg_log_one_sub_le {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    -log (1 - q) ≤ 2 * q * log 2 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num) (show 0 ≤ 1 - 2 * q by linarith)
    (show 0 ≤ 2 * q by linarith) (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
  rw [show 1 - 2 * q + 2 * q * (1 / 2) = 1 - q by ring, one_div, log_inv] at h
  linarith

theorem log_half : log (1 / 2) = -log 2 := by rw [one_div, log_inv]

/-! ### Lemma 7 -/

/-- The endpoint function of Case 1. -/
noncomputable def clipEndpoint (q : ℝ) : ℝ := -log (1 - q) + (1 + q) / (1 - q) * log (1 / q)

theorem clipEndpoint_hasDerivAt {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt clipEndpoint ((q - 1 - 2 * q * log q) / (q * (1 - q) ^ 2)) q := by
  have h0 := hq.1.ne'
  have h1 := (sub_pos.mpr hq.2).ne'
  have a1 := (log_one_sub_hasDerivAt hq.2).neg
  have a2 := ((hasDerivAt_id q).const_add 1).fun_div ((hasDerivAt_id q).const_sub 1) h1
  have a3 := (hasDerivAt_log h0).neg
  have h := a1.add (a2.fun_mul a3)
  refine (HasDerivAt.congr_deriv h ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · simp only [id, Pi.neg_apply]
    field_simp
    ring
  · simp [clipEndpoint, log_inv]

theorem clipEndpoint_exp_neg_two : clipEndpoint (exp (-2)) < 4 * log 2 := by
  obtain ⟨h1, h2⟩ := exp_neg_two_bounds
  have hl : log (1 / exp (-2)) = 2 := by rw [one_div, log_inv, log_exp]; norm_num
  have hs := (log_series_bounds (a := 1 / (1 - 0.13534)) (by norm_num) 4).2
  norm_num [Finset.sum_range_succ] at hs
  have hm : -log (1 - exp (-2)) ≤ log (50000 / 43233) := by
    rw [← log_inv]
    apply log_le_log (inv_pos.mpr (by linarith))
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hf : (1 + exp (-2)) / (1 - exp (-2)) ≤ 1.13534 / 0.86466 := by
    apply div_le_div₀ <;> linarith
  have l2 := log_two_bounds
  unfold clipEndpoint
  rw [hl]
  linarith [l2.1]

theorem clipEndpoint_half : clipEndpoint (1 / 2) = 4 * log 2 := by
  unfold clipEndpoint
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, log_half, one_div_one_div]
  ring

/-- Case 1 of Lemma 7: the endpoint function is at most `4 log 2` on `[e⁻², 1/2]`. -/
theorem clipEndpoint_le {q : ℝ} (h1 : exp (-2) ≤ q) (h2 : q ≤ 1 / 2) :
    clipEndpoint q ≤ 4 * log 2 := by
  have h0 : 0 < exp (-2) := exp_pos _
  let g : ℝ → ℝ := fun q => q - 1 - 2 * q * log q
  have hgd (t : ℝ) (ht : 0 < t) : HasDerivAt g (-1 - 2 * log t) t := by
    have h := ((hasDerivAt_id t).sub_const 1).sub
      (((hasDerivAt_id t).const_mul 2).fun_mul (hasDerivAt_log ht.ne'))
    refine HasDerivAt.congr_deriv h ?_
    simp only [id]
    field_simp
    ring
  have hg {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 / 2) : g s ≤ g t := by
    refine le_of_interval_deriv_nonneg hst (fun z hz => hgd z (hs.trans_le hz.1)) (fun z hz => ?_)
    have h3 : log z ≤ log (1 / 2) := log_le_log (hs.trans hz.1) (hz.2.le.trans ht)
    rw [one_div, log_inv] at h3
    linarith [log_two_bounds.1]
  have hd (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :=
    clipEndpoint_hasDerivAt (q := t) ⟨ht0, by linarith⟩
  have hden (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < t * (1 - t) ^ 2 :=
    mul_pos ht0 (pow_pos (by linarith) 2)
  rcases le_total 0 (g q) with hgq | hgq
  · rw [← clipEndpoint_half]
    have hq0 := h0.trans_le h1
    exact le_of_interval_deriv_nonneg h2 (fun t ht => hd t (hq0.trans_le ht.1) ht.2)
      (fun t ht => div_nonneg (hgq.trans (hg hq0 ht.1.le ht.2.le))
        (hden t (hq0.trans ht.1) ht.2.le).le)
  · refine le_trans ?_ clipEndpoint_exp_neg_two.le
    have := le_of_interval_deriv_nonneg (f := fun t => -clipEndpoint t) h1
      (fun t ht => (hd t (h0.trans_le ht.1) (ht.2.trans h2)).neg)
      (fun t ht => by
        rw [neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg ((hg (h0.trans ht.1) ht.2.le h2).trans hgq)
          (hden t (h0.trans ht.1) (ht.2.le.trans h2)).le)
    linarith

/-- The scalar inequality `ψ(L) ≥ 2 log 2` of Case 2. -/
theorem clip_psi_lower {L : ℝ} (hL : 2 ≤ L) :
    2 * log 2 ≤ (1 - log 2) * L + exp (-L) * (L ^ 2 + L + 1) - exp (-(2 * L)) * L := by
  have l2 := log_two_bounds
  obtain ⟨e1, e2⟩ := exp_neg_two_bounds
  have hE0 : 0 < exp (-L) := exp_pos _
  have hE2 : exp (-L) ≤ exp (-2) := exp_le_exp.mpr (by linarith)
  have hsq : exp (-(2 * L)) = exp (-L) * exp (-L) := by rw [← exp_add]; ring_nf
  have hEp : exp (-L) * exp (-L) * L ≤ exp (-L) * (0.13534 * L) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hE0.le
    exact mul_le_mul_of_nonneg_right (hE2.trans e2.le) (by linarith)
  have hP : 0 < L ^ 2 + L + 1 - 0.13534 * L := by nlinarith
  suffices h : 2 * log 2 ≤ (1 - log 2) * L + exp (-L) * (L ^ 2 + L + 1 - 0.13534 * L) by
    rw [hsq]; nlinarith
  have htan (c : ℝ) : exp (-c) * (1 + c - L) ≤ exp (-L) := by
    have : exp (-L) = exp (-c) * exp (c - L) := by rw [← exp_add]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c - L)]) (exp_pos _).le
  have hlin : 0.3068528 * L ≤ (1 - log 2) * L :=
    mul_le_mul_of_nonneg_right (by linarith [l2.2]) (by linarith)
  have hgoal : 2 * log 2 ≤ 1.3862944 := by linarith [l2.2]
  have hcase {k c : ℝ} (hk : k ≤ exp (-c)) (hc : L ≤ 1 + c)
      (h : 1.3862944 ≤ 0.3068528 * L + k * (1 + c - L) * (L ^ 2 + L + 1 - 0.13534 * L)) :
      2 * log 2 ≤ (1 - log 2) * L + exp (-L) * (L ^ 2 + L + 1 - 0.13534 * L) := by
    have h3 : k * (1 + c - L) ≤ exp (-L) :=
      (mul_le_mul_of_nonneg_right hk (by linarith)).trans (htan c)
    have := mul_le_mul_of_nonneg_right h3 hP.le
    linarith
  by_cases h1 : L ≤ 2.4
  · refine hcase (k := 0.13533) (c := 2) e1.le (by linarith) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h1)) (by linarith : 0 ≤ L)]
  by_cases h2 : L ≤ 3.6
  · push Not at h1
    refine hcase (k := 0.0497) (c := 3) exp_neg_three_lower.le (by linarith) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2)) (by linarith : 0 ≤ L)]
  by_cases h3 : L ≤ 4.6
  · push Not at h2
    refine hcase (k := 0.0183) (c := 4) exp_neg_four_lower.le (by linarith) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h3),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h3)) (by linarith : 0 ≤ L)]
  · push Not at h3
    have : 0 < exp (-L) * (L ^ 2 + L + 1 - 0.13534 * L) := mul_pos hE0 hP
    linarith

theorem dictatorConstant_sub_one_mul_log_le_sparse {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hL : 2 ≤ log (1 / q)) : (dictatorConstant q - 1) * log (1 / q) ≤ 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set L := log (1 / q) with hLdef
  have hlogq : log q = -L := by rw [hLdef, one_div, log_inv, neg_neg]
  have hqe : q = exp (-L) := by rw [← hlogq, exp_log hq.1]
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have l2 := log_two_bounds
  have hql : q ≤ -log (1 - q) := by linarith [log_le_sub_one_of_pos hq1]
  have hqsmall : q ≤ exp (-2) := by rw [hqe]; exact exp_le_exp.mpr (by linarith)
  have hne : (1 / 2 : ℝ) ≠ q := by
    intro h; linarith [exp_neg_two_bounds.2]
  have hDpos : 0 < L - 2 * log 2 + q := by linarith [l2.2, hq.1]
  have e1 : 2 * binaryKL (1 / 2) q = L - 2 * log 2 - log (1 - q) := by
    rw [binaryKL_eq hhalf hq, hlogq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, log_half]
    ring
  have e2 : binaryKL q (1 / 2) = log 2 - q * L + (1 - q) * log (1 - q) := by
    rw [binaryKL_eq hq hhalf, hlogq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, log_half]
    ring
  have hd : 0 < binaryKL (1 / 2) q := by linarith
  have hc := dictatorConstant_le hhalf hq hne
  rw [binaryKL_symmetrized hhalf hq, add_div, div_self hd.ne'] at hc
  have hpsi := clip_psi_lower hL
  have hsq : exp (-(2 * L)) = q * q := by rw [hqe, ← exp_add]; ring_nf
  rw [hsq, ← hqe] at hpsi
  have hkey : binaryKL q (1 / 2) * L ≤ 2 * binaryKL (1 / 2) q := by
    have h1 : (1 - q) * log (1 - q) ≤ -(q * (1 - q)) := by nlinarith
    have h2 : binaryKL q (1 / 2) * L ≤ (log 2 - q * L - q * (1 - q)) * L := by
      rw [e2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [e1]
    nlinarith
  have hratio : binaryKL q (1 / 2) / binaryKL (1 / 2) q * L ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact hkey
  calc (dictatorConstant q - 1) * L ≤ binaryKL q (1 / 2) / binaryKL (1 / 2) q * L :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ 2 := hratio

/-- Lemma 7, first bound, which is also Lemma 2(c). -/
theorem dictatorConstant_sub_one_mul_log_le {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    (dictatorConstant q - 1) * log (1 / q) ≤ 2 := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  rcases le_total 2 (log (1 / q)) with h | h
  · exact dictatorConstant_sub_one_mul_log_le_sparse hq' h
  · have h1 := one_le_dictatorConstant hq'
    have h2 := dictatorConstant_le_two hq'
    have h3 : 0 ≤ log (1 / q) := log_nonneg ((one_le_div hq).mpr (by linarith))
    nlinarith

/-- The upper clipping threshold `L₊`. -/
noncomputable def clipUpper (q : ℝ) : ℝ := dictatorConstant q * (log (1 / q) / (1 - q))

/-- The lower clipping threshold `L₋`. -/
noncomputable def clipLower (q : ℝ) : ℝ := -(dictatorConstant q * (-log (1 - q) / q))

/-- Lemma 7, second bound: `ℓ(q) + L₊ ≤ 4 log 2`. -/
theorem logOdds_add_clipUpper_le {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1 / 2) :
    logOdds q + clipUpper q ≤ 4 * log 2 := by
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have hq1 : 0 < 1 - q := by linarith
  have hlogq : log q = -log (1 / q) := by rw [one_div, log_inv, neg_neg]
  rcases le_total 2 (log (1 / q)) with h | h
  · have hc := dictatorConstant_sub_one_mul_log_le hq hhalf
    set L := log (1 / q) with hLdef
    have hqe : q = exp (-L) := by rw [← hlogq, exp_log hq]
    have hqs : q ≤ exp (-2) := by rw [hqe]; exact exp_le_exp.mpr (by linarith)
    have he2 := exp_neg_two_bounds.2
    have hqL : q * L ≤ 2 * exp (-2) := by
      have : exp (-2) = q * exp (L - 2) := by rw [hqe, ← exp_add]; ring_nf
      rw [this]
      nlinarith [add_one_le_exp (L - 2)]
    have h1 : logOdds q + clipUpper q = -log (1 - q) + ((dictatorConstant q - 1) * L + q * L) / (1 - q) := by
      rw [logOdds_eq hq', hlogq, clipUpper]
      field_simp
      ring
    rw [h1]
    refine le_trans ?_ clipEndpoint_exp_neg_two.le
    have hl : log (1 / exp (-2)) = 2 := by rw [one_div, log_inv, log_exp]; norm_num
    unfold clipEndpoint
    rw [hl]
    have h2 : log (1 - exp (-2)) ≤ log (1 - q) := log_le_log (by linarith) (by linarith)
    have h3 : ((dictatorConstant q - 1) * L + q * L) / (1 - q) ≤
        (2 + 2 * exp (-2)) / (1 - exp (-2)) := by
      apply div_le_div₀ <;> linarith [exp_pos (-2 : ℝ)]
    have h4 : (1 + exp (-2)) / (1 - exp (-2)) * 2 = (2 + 2 * exp (-2)) / (1 - exp (-2)) := by ring
    linarith
  · have hqe : exp (-2) ≤ q := by
      rw [← exp_log hq, hlogq]; exact exp_le_exp.mpr (by linarith)
    refine le_trans ?_ (clipEndpoint_le hqe hhalf)
    have h3 : 0 ≤ log (1 / q) := log_nonneg ((one_le_div hq).mpr (by linarith))
    have h2 := dictatorConstant_le_two hq'
    have h1 : clipUpper q ≤ 2 * (log (1 / q) / (1 - q)) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg h3 hq1.le)
    have h4 : clipEndpoint q = logOdds q + 2 * (log (1 / q) / (1 - q)) := by
      rw [logOdds_eq hq', hlogq, clipEndpoint]
      field_simp
      ring
    linarith

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
