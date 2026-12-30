import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Exog

/-!
# The feedback capacity of `W_exog(t)` is piecewise affine with kinks exactly at `2^{-k}`
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- Sign of `t A(w) - B(w)` for `t` between `2^e` and `2^{e+1}`. -/
noncomputable def sg (e : ℤ) (w : List Bool) : ℝ := if -dw w ≤ e then 1 else -1

theorem sg_abs (e : ℤ) (w : List Bool) : |sg e w| = 1 := by unfold sg; split_ifs <;> norm_num

theorem Bw_eq_Aw (w : List Bool) : Bw w = Aw w * (2 : ℝ) ^ (-dw w) := by
  rw [Aw_eq_Bw, mul_assoc, ← zpow_add₀ (by norm_num)]; simp

theorem abs_eq_sg {e : ℤ} {t : ℝ} (h1 : (2 : ℝ) ^ e ≤ t) (h2 : t ≤ 2 ^ (e + 1)) (w : List Bool) :
    |t * Aw w - Bw w| = sg e w * (t * Aw w - Bw w) := by
  have hA := (AB_bounds w).1
  rw [Bw_eq_Aw]
  unfold sg
  split_ifs with h
  · have : (2 : ℝ) ^ (-dw w) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) h
    rw [abs_of_nonneg (by nlinarith)]; ring
  · have : (2 : ℝ) ^ (e + 1) ≤ 2 ^ (-dw w) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [abs_of_nonpos (by nlinarith)]; ring

/-- Slope on `[2^e, 2^{e+1}]`. -/
noncomputable def slp (e : ℤ) : ℝ := Eword fun w => sg e w * Aw w
/-- Intercept on `[2^e, 2^{e+1}]`. -/
noncomputable def icp (e : ℤ) : ℝ := Eword fun w => sg e w * Bw w

/-- `E|t A - B|` is affine on every dyadic interval. -/
theorem fE_affine {e : ℤ} {t : ℝ} (h1 : (2 : ℝ) ^ e ≤ t) (h2 : t ≤ 2 ^ (e + 1)) :
    fE t = t * slp e - icp e := by
  have hb : ∀ w, |sg e w * Aw w| ≤ 1 ∧ |sg e w * Bw w| ≤ 1 := fun w => by
    rw [abs_mul, abs_mul, sg_abs, one_mul, one_mul]; exact AB_abs w
  unfold fE slp icp
  rw [← Eword_const_mul, sub_eq_add_neg, ← neg_one_mul, ← Eword_const_mul,
    ← Eword_add (B := |t|) (B' := 1)]
  · congr 1; funext w; rw [abs_eq_sg h1 h2]; ring
  · intro w; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb w).1
  · intro w; rw [abs_mul]; simpa using (hb w).2

/-- The slope jumps at every `2^{-k}`. -/
theorem slp_jump (k : ℕ) : 0 < slp (-(k : ℤ)) - slp (-(k : ℤ) - 1) := by
  have hb : ∀ e w, |sg e w * Aw w| ≤ 1 := fun e w => by
    rw [abs_mul, sg_abs, one_mul]; exact (AB_abs w).1
  have e1 : slp (-(k : ℤ)) - slp (-(k : ℤ) - 1) =
      Eword fun w => if dw w = k then 2 * Aw w else 0 := by
    unfold slp
    rw [sub_eq_add_neg, ← neg_one_mul (Eword fun w => sg (-(k : ℤ) - 1) w * Aw w), ← Eword_const_mul,
      ← Eword_add (B := 1) (B' := 1) (hb _) (fun w => by rw [abs_mul]; simpa using hb _ w)]
    congr 1; funext w
    unfold sg
    by_cases h : dw w = k
    · rw [if_pos (by omega), if_neg (by omega), if_pos h]; ring
    · rw [if_neg h]
      by_cases h' : -dw w ≤ -(k : ℤ)
      · rw [if_pos h', if_pos (by omega)]; ring
      · rw [if_neg h', if_neg (by omega)]; ring
  rw [e1]
  have hA := fun w => AB_bounds w
  refine lt_of_lt_of_le ?_ (Eword_ge_single (B := 2) (fun w => ?_) (fun w => ?_) (List.replicate k true))
  · have : dw (List.replicate k true) = k := by rw [dw_eq]; simp [List.count_replicate]
    rw [if_pos this]
    have := (hA (List.replicate k true)).1
    positivity
  · split_ifs; exacts [by have := (hA w).1; positivity, le_rfl]
  · split_ifs
    · have := (AB_abs w).1; rw [abs_of_pos (hA w).1] at this; linarith
    · norm_num

theorem half_pow_zpow (k : ℕ) : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Second difference at a kink. -/
theorem second_diff (k : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ (1 / 2) ^ k / 2) :
    fE ((1 / 2) ^ k + h) + fE ((1 / 2) ^ k - h) - 2 * fE ((1 / 2) ^ k) =
      h * (slp (-(k : ℤ)) - slp (-(k : ℤ) - 1)) := by
  set t : ℝ := (1 / 2) ^ k
  have ht : t = (2 : ℝ) ^ (-(k : ℤ)) := half_pow_zpow k
  have ht0 : 0 < t := by positivity
  have e1 : (2 : ℝ) ^ (-(k : ℤ) + 1) = 2 * t := by rw [zpow_add₀ (by norm_num), ← ht, zpow_one]; ring
  have e2 : (2 : ℝ) ^ (-(k : ℤ) - 1) = t / 2 := by rw [zpow_sub₀ (by norm_num), ← ht, zpow_one]
  have a1 := fE_affine (e := -(k : ℤ)) (t := t + h) (by rw [← ht]; linarith) (by rw [e1]; linarith)
  have a2 := fE_affine (e := -(k : ℤ) - 1) (t := t - h) (by rw [e2]; linarith)
    (by rw [sub_add_cancel, ← ht]; linarith)
  have a3 := fE_affine (e := -(k : ℤ)) (t := t) ht.symm.le (by rw [e1]; linarith)
  have a4 := fE_affine (e := -(k : ℤ) - 1) (t := t) (by rw [e2]; linarith)
    (by rw [sub_add_cancel, ← ht])
  linear_combination a1 + a2 - a3 - a4

/-- Away from the powers of two the function is affine nearby. -/
theorem fE_local {t : ℝ} (h0 : 0 < t) (ht2 : t < 2) (hne : ∀ k : ℕ, t ≠ (1 / 2) ^ k) :
    ∃ e : ℤ, (2 : ℝ) ^ e < t ∧ t < 2 ^ (e + 1) := by
  obtain ⟨e, h1, h2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  refine ⟨e, h1.lt_of_ne fun h => ?_, h2⟩
  have he : e < 1 := by
    by_contra hcon
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_one] at this; linarith
  apply hne (-e).toNat
  rw [half_pow_zpow, ← h]; congr 1; omega

/-- Kink set of `E|t A - B|`, in terms of symmetric second differences. -/
theorem kink_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    (∀ δ > 0, ∃ h, 0 < h ∧ h < δ ∧ 0 < t - h ∧ t + h < 2 ∧ fE (t + h) + fE (t - h) ≠ 2 * fE t) ↔
      ∃ k : ℕ, t = (1 / 2) ^ k := by
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨e, h1, h2⟩ := fE_local ht.1 ht.2 hcon
    obtain ⟨h, h3, h4, -, -, h5⟩ := H (min (t - 2 ^ e) (2 ^ (e + 1) - t))
      (lt_min (by linarith) (by linarith))
    have h6 := lt_min_iff.1 h4
    apply h5
    rw [fE_affine (e := e) (t := t + h) (by linarith) (by linarith [h6.2]),
      fE_affine (e := e) (t := t - h) (by linarith [h6.1]) (by linarith),
      fE_affine (e := e) (t := t) h1.le h2.le]
    ring
  · rintro ⟨k, rfl⟩ δ hδ
    have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨min (δ / 2) ((1 / 2) ^ k / 2), lt_min (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · linarith [min_le_right (δ / 2) ((1 / 2 : ℝ) ^ k / 2)]
    · linarith [min_le_right (δ / 2) ((1 / 2 : ℝ) ^ k / 2)]
    · have h := second_diff k (h := min (δ / 2) ((1 / 2) ^ k / 2)) (lt_min (by linarith) (by linarith))
        (min_le_right _ _)
      have := mul_pos (lt_min (by linarith) (by linarith) : 0 < min (δ / 2) ((1 / 2 : ℝ) ^ k / 2))
        (slp_jump k)
      intro h'; linarith

/-- The exact set of points of `(0, 2)` where `E|t A - B|` is not differentiable. -/
theorem fE_not_diff_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    ¬ DifferentiableAt ℝ fE t ↔ ∃ k : ℕ, t = (1 / 2) ^ k := by
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨e, h1, h2⟩ := fE_local ht.1 ht.2 hcon
    apply H
    have : fE =ᶠ[nhds t] fun s => s * slp e - icp e := by
      filter_upwards [Ioo_mem_nhds h1 h2] with s hs
      exact fE_affine hs.1.le hs.2.le
    exact (((differentiableAt_id.mul_const _).sub_const _ :
      DifferentiableAt ℝ (fun s : ℝ => s * slp e - icp e) t)).congr_of_eventuallyEq this
  · rintro ⟨k, rfl⟩ hd
    set t : ℝ := (1 / 2) ^ k
    set j := slp (-(k : ℤ)) - slp (-(k : ℤ) - 1)
    have hj : 0 < j := slp_jump k
    have hp : (0 : ℝ) < t := by positivity
    obtain ⟨m, hm⟩ : ∃ m, HasDerivAt fE m t := ⟨_, hd.hasDerivAt⟩
    have h1 : HasDerivAt (fun h => fE (t + h)) m 0 := by
      have := HasDerivAt.comp_const_add t 0 (f := fE) (f' := m) (by simpa using hm); exact this
    have h2 : HasDerivAt (fun h => fE (t - h)) (-m) 0 := by
      have := HasDerivAt.comp_const_sub t 0 (f := fE) (f' := m) (by simpa using hm); exact this
    have h3 : HasDerivAt (fun h => fE (t + h) + fE (t - h) - 2 * fE t) 0 0 := by
      have := (h1.add h2).sub_const (2 * fE t)
      rwa [add_neg_cancel] at this
    have h4 := h3.tendsto_slope_zero_right
    have h5 : Filter.Tendsto (fun h : ℝ => h⁻¹ • (fE (t + (0 + h)) + fE (t - (0 + h)) - 2 * fE t -
        (fE (t + 0) + fE (t - 0) - 2 * fE t))) (nhdsWithin 0 (Set.Ioi 0)) (nhds j) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < t / 2)] with h hh
      rw [zero_add, add_zero, sub_zero, second_diff k hh.1 hh.2.le, smul_eq_mul]
      have : fE t + fE t - 2 * fE t = 0 := by ring
      rw [this, sub_zero, inv_mul_cancel_left₀ hh.1.ne']
    exact hj.ne (tendsto_nhds_unique h4 h5)

theorem fE_bd (t : ℝ) (w : List Bool) : |(|t * Aw w - Bw w|)| ≤ |t| + 1 := by
  rw [abs_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ (AB_abs w).2)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (AB_abs w).1

theorem fE_convex : ConvexOn ℝ Set.univ fE := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold fE
  rw [← Eword_const_mul, ← Eword_const_mul,
    ← Eword_add (B := a * (|s| + 1)) (B' := b * (|t| + 1))]
  · refine Eword_mono (B := a * (|s| + 1) + b * (|t| + 1)) (fun w => abs_nonneg _) (fun w => ?_) fun w => ?_
    · have : (a * s + b * t) * Aw w - Bw w = a * (s * Aw w - Bw w) + b * (t * Aw w - Bw w) := by
        linear_combination (Bw w) * hab
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    · have h1 := fE_bd s w
      have h2 := fE_bd t w
      rw [abs_abs] at h1 h2
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · intro w; rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (fE_bd s w) ha
  · intro w; rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left (fE_bd t w) hb

theorem fE_continuous : Continuous fE :=
  continuousOn_univ.1 (fE_convex.continuousOn isOpen_univ)

/-- The feedback capacity as a function of the parameter (zero outside `(0, 2)`). -/
noncomputable def capCurve (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioo (0 : ℝ) 2 then (Wexog t ht).capFb else 0

theorem capCurve_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) : capCurve t = 1 / 16 + 1 / 192 * fE t := by
  rw [capCurve, dif_pos ht, capFb_exog]

/-- Continuity, convexity and the exact nondifferentiability set of the feedback capacity. -/
theorem capCurve_shape : ContinuousOn capCurve (Set.Ioo 0 2) ∧ ConvexOn ℝ (Set.Ioo 0 2) capCurve ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 2, (¬ DifferentiableAt ℝ capCurve t ↔ ∃ k : ℕ, t = (1 / 2) ^ k) := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · refine ContinuousOn.congr (f := fun t => 1 / 16 + 1 / 192 * fE t) ?_ fun t ht => capCurve_eq ht
    exact (continuous_const.add (continuous_const.mul fE_continuous)).continuousOn
  · refine ConvexOn.congr (f := fun t => 1 / 16 + 1 / 192 * fE t) ?_ fun t ht => (capCurve_eq ht).symm
    have h := (fE_convex.subset (Set.subset_univ (Set.Ioo 0 2)) (convex_Ioo 0 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 192)
    have h' := h.add_const (1 / 16)
    refine h'.congr fun t _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [← fE_not_diff_iff ht, not_iff_not]
    have he : capCurve =ᶠ[nhds t] fun s => 1 / 16 + 1 / 192 * fE s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using capCurve_eq hs
    rw [he.differentiableAt_iff]
    constructor
    · intro h
      have h1 := (h.sub_const (1 / 16)).const_mul 192
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      change fE s = 192 * (1 / 16 + 1 / 192 * fE s - 1 / 16); ring
    · intro h; exact (h.const_mul _).const_add _

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
