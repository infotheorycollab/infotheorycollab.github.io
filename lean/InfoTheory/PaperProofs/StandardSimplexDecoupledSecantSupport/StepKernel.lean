import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.Secant
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp Step-Kernel Mean Bound (Lemma 3) & Full Decoupled Secant Angular Inequality (Theorem 1)

Completes Lemma 3 (`lem:step`) and Theorem 1 (`thm:secant`) for all `a ≥ 0` and all
probability triples `p, q ∈ Δ_2`:
1. `stepKernel_meanFunctional_le`: for `t ∈ (0, 2/3]`, `cG_{r_t}(m) ≤ (3/2) t² |M|²`.
2. `c1_trunc_meanFunctional_le`: for any `C¹` nonnegative nonincreasing kernel `r` on `[0, 2/3]`
   with `r(2/3) = 0` (extended symmetrically to `[0, 2]` by `r(2 - w) = r(w)` and `0` on `[2/3, 4/3]`),
   `cG_r(m) ≤ (3 ∫_0^{2/3} w r(w) dw) |M|²`.
3. `decoupled_secant_angular_md` & `decoupled_secant_angular_XY`: full Theorem 1 (`thm:secant`)
   for every `a ≥ 0` and every `p, q ∈ Δ_2`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory
open scoped BigOperators

/-- Even 2-periodic step kernel on `[0, 2]`: `1` on `[0, t] ∪ [2 - t, 2]`, `0` elsewhere. -/
noncomputable def stepKernel (t : ℝ) (w : ℝ) : ℝ :=
  if w ≤ t ∨ 2 - t ≤ w then 1 else 0

/-- Exact formula for `triangleIntegral (stepKernel t) s` for `t ∈ (0, 2/3]` and `s ∈ [0, 2]`:
`J_{r_t}(s) = (s t - t²/2) + (1/2) max(t - s, 0)² + (1/2) max(s - (2 - t), 0)²`. -/
theorem triangleIntegral_stepKernel {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 2 / 3)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    triangleIntegral (stepKernel t) s =
      (s * t - t ^ 2 / 2) + (1 / 2) * (max (t - s) 0) ^ 2 +
        (1 / 2) * (max (s - (2 - t)) 0) ^ 2 := by
  unfold triangleIntegral
  -- Split into three cases: `s ≤ t`, `t ≤ s ≤ 2 - t`, `2 - t ≤ s`
  rcases le_total s t with hst | hts
  · -- Case `0 ≤ s ≤ t`: on `[0, s]`, `stepKernel t w = 1`
    have hcongr : ∀ w ∈ uIcc 0 s, (s - w) * stepKernel t w = s - w := by
      intro w hw
      rw [uIcc_of_le hs0] at hw
      have hw_le : w ≤ t := hw.2.trans hst
      rw [stepKernel, if_pos (Or.inl hw_le), mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    have hval : ∫ w in (0 : ℝ)..s, (s - w) = s ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ => s) (g := fun w => w)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp; ring
    rw [hval, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total s (2 - t) with hs_mid | hs_hi
    · -- Case `t ≤ s ≤ 2 - t`: integral over `[0, t]` is `s t - t²/2`, over `[t, s]` is `0`
      have h1 : IntervalIntegrable (fun w => (s - w) * stepKernel t w) volume 0 t := by
        apply ((continuous_const (y := s)).sub continuous_id).intervalIntegrable 0 t |>.congr_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
        rw [uIoc_of_le ht0.le] at hw
        change s - w = (s - w) * stepKernel t w
        rw [stepKernel, if_pos (Or.inl hw.2), mul_one]
      have h2 : IntervalIntegrable (fun w => (s - w) * stepKernel t w) volume t s := by
        apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        have hopen : ∀ᵐ w ∂(volume.restrict (uIoc t s)), w ≠ 2 - t :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hopen] with w hw hne2
        rw [uIoc_of_le hts] at hw
        have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
          push Not; exact ⟨hw.1, lt_of_le_of_ne (hw.2.trans hs_mid) hne2⟩
        change (0 : ℝ) = (s - w) * stepKernel t w
        rw [stepKernel, if_neg hnot, mul_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hi1 : ∫ w in (0 : ℝ)..t, (s - w) * stepKernel t w = s * t - t ^ 2 / 2 := by
        have hc : ∀ w ∈ uIcc 0 t, (s - w) * stepKernel t w = s - w := by
          intro w hw; rw [uIcc_of_le ht0.le] at hw; rw [stepKernel, if_pos (Or.inl hw.2), mul_one]
        rw [intervalIntegral.integral_congr hc,
          intervalIntegral.integral_sub (f := fun _ => s) (g := fun w => w)
            (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        simp; ring
      have hi2 : ∫ w in t..s, (s - w) * stepKernel t w = 0 := by
        have hc : ∀ᵐ w ∂volume, w ∈ uIoc t s → (s - w) * stepKernel t w = 0 := by
          have hne : ∀ᵐ w ∂volume, w ≠ 2 - t := by
            rw [ae_iff]; simp [Real.volume_singleton]
          filter_upwards [hne] with w hw_ne hw
          rw [uIoc_of_le hts] at hw
          have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
            push Not; exact ⟨hw.1, lt_of_le_of_ne (hw.2.trans hs_mid) hw_ne⟩
          rw [stepKernel, if_neg hnot, mul_zero]
        rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
      rw [hi1, hi2, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · -- Case `2 - t ≤ s ≤ 2`: split `[0, t]`, `[t, 2 - t]`, `[2 - t, s]`
      have ht_le_2t : t ≤ 2 - t := by linarith
      have h1 : IntervalIntegrable (fun w => (s - w) * stepKernel t w) volume 0 t := by
        apply ((continuous_const (y := s)).sub continuous_id).intervalIntegrable 0 t |>.congr_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
        rw [uIoc_of_le ht0.le] at hw
        change s - w = (s - w) * stepKernel t w
        rw [stepKernel, if_pos (Or.inl hw.2), mul_one]
      have h2 : IntervalIntegrable (fun w => (s - w) * stepKernel t w) volume t (2 - t) := by
        apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        have hne : ∀ᵐ w ∂(volume.restrict (uIoc t (2 - t))), w ≠ 2 - t :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with w hw hne2
        rw [uIoc_of_le ht_le_2t] at hw
        have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
          push Not; exact ⟨hw.1, lt_of_le_of_ne hw.2 hne2⟩
        change (0 : ℝ) = (s - w) * stepKernel t w
        rw [stepKernel, if_neg hnot, mul_zero]
      have h3 : IntervalIntegrable (fun w => (s - w) * stepKernel t w) volume (2 - t) s := by
        apply ((continuous_const (y := s)).sub continuous_id).intervalIntegrable (2 - t) s |>.congr_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
        rw [uIoc_of_le hs_hi] at hw
        change s - w = (s - w) * stepKernel t w
        rw [stepKernel, if_pos (Or.inr hw.1.le), mul_one]
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hi1 : ∫ w in (0 : ℝ)..t, (s - w) * stepKernel t w = s * t - t ^ 2 / 2 := by
        have hc : ∀ w ∈ uIcc 0 t, (s - w) * stepKernel t w = s - w := by
          intro w hw; rw [uIcc_of_le ht0.le] at hw; rw [stepKernel, if_pos (Or.inl hw.2), mul_one]
        rw [intervalIntegral.integral_congr hc,
          intervalIntegral.integral_sub (f := fun _ => s) (g := fun w => w)
            (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        simp; ring
      have hi2 : ∫ w in t..(2 - t), (s - w) * stepKernel t w = 0 := by
        have hc : ∀ᵐ w ∂volume, w ∈ uIoc t (2 - t) → (s - w) * stepKernel t w = 0 := by
          have hne : ∀ᵐ w ∂volume, w ≠ 2 - t := by rw [ae_iff]; simp [Real.volume_singleton]
          filter_upwards [hne] with w hw_ne hw
          rw [uIoc_of_le ht_le_2t] at hw
          have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
            push Not; exact ⟨hw.1, lt_of_le_of_ne hw.2 hw_ne⟩
          rw [stepKernel, if_neg hnot, mul_zero]
        rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
      have hi3 : ∫ w in (2 - t)..s, (s - w) * stepKernel t w = (1 / 2) * (s - (2 - t)) ^ 2 := by
        have hc : ∀ w ∈ uIcc (2 - t) s, (s - w) * stepKernel t w = s - w := by
          intro w hw; rw [uIcc_of_le hs_hi] at hw; rw [stepKernel, if_pos (Or.inr hw.1), mul_one]
        rw [intervalIntegral.integral_congr hc,
          intervalIntegral.integral_sub (f := fun _ => s) (g := fun w => w)
            (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        simp; ring
      rw [hi1, hi2, hi3, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring

/-- Ordered-triple case analysis for Lemma 3 (`eq:step-bound`):
for `0 ≤ a ≤ b ≤ c`, `a + b + c = 1`, `0 < t ≤ 2/3`:
`∑_{m ∈ {a,b,c}} [(max(t/2 - m, 0))² + (max(m - 1 + t/2, 0))²] ≤ (3/2) t² ((a - 1/3)² + (b - 1/3)² + (c - 1/3)²)`. -/
private lemma step_quadratic_ordered {t a b c : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 2 / 3)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c = 1) :
    (max (t / 2 - a) 0) ^ 2 + (max (a - 1 + t / 2) 0) ^ 2 +
    ((max (t / 2 - b) 0) ^ 2 + (max (b - 1 + t / 2) 0) ^ 2) +
    ((max (t / 2 - c) 0) ^ 2 + (max (c - 1 + t / 2) 0) ^ 2) ≤
      (3 / 2) * t ^ 2 * ((a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2) := by
  -- Note `a ≤ 1/3` and `b ≤ 1/2`, so `a - 1 + t/2 ≤ 0` and `b - 1 + t/2 ≤ 0` always!
  have ha_hi : a - 1 + t / 2 ≤ 0 := by linarith
  have hb_hi : b - 1 + t / 2 ≤ 0 := by linarith
  have hc_lo : t / 2 - c ≤ 0 := by linarith
  rw [max_eq_right ha_hi, max_eq_right hb_hi, max_eq_right hc_lo]
  simp only [sq, zero_mul, add_zero, zero_add]
  rcases le_or_gt (t / 2) a with h1 | h1
  · -- Case 1: `t/2 ≤ a ≤ b ≤ c`
    have h2 : t / 2 - b ≤ 0 := by linarith
    have h3 : c - 1 + t / 2 ≤ 0 := by linarith
    rw [max_eq_right (by linarith : t / 2 - a ≤ 0), max_eq_right h2, max_eq_right h3]
    simp only [zero_mul, add_zero]
    have hnn1 : 0 ≤ (a - 1 / 3) * (a - 1 / 3) := mul_self_nonneg _
    have hnn2 : 0 ≤ (b - 1 / 3) * (b - 1 / 3) := mul_self_nonneg _
    have hnn3 : 0 ≤ (c - 1 / 3) * (c - 1 / 3) := mul_self_nonneg _
    nlinarith [mul_self_nonneg t]
  · rcases le_or_gt (t / 2) b with h2 | h2
    · -- Case 2: `a < t/2 ≤ b ≤ c`
      have h3 : c - 1 + t / 2 ≤ 0 := by linarith
      rw [max_eq_left (by linarith : 0 ≤ t / 2 - a), max_eq_right (by linarith : t / 2 - b ≤ 0),
        max_eq_right h3]
      simp only [zero_mul, add_zero]
      have hlin : t / 2 - a ≤ (3 * t / 2) * (1 / 3 - a) := by nlinarith
      have hsq1 : (t / 2 - a) * (t / 2 - a) ≤ (9 / 4) * (t * t) * ((1 / 3 - a) * (1 / 3 - a)) := by
        have h0 : 0 ≤ t / 2 - a := by linarith
        nlinarith [mul_self_le_mul_self h0 hlin]
      have hcs : (3 / 2) * ((1 / 3 - a) * (1 / 3 - a)) ≤
          (a - 1 / 3) * (a - 1 / 3) + (b - 1 / 3) * (b - 1 / 3) + (c - 1 / 3) * (c - 1 / 3) := by
        nlinarith [sq_nonneg (b - c)]
      nlinarith [mul_self_nonneg t]
    · -- Case 3: `a ≤ b < t/2`
      rw [max_eq_left (by linarith : 0 ≤ t / 2 - a), max_eq_left (by linarith : 0 ≤ t / 2 - b)]
      set x := 1 / 3 - a
      set y := 1 / 3 - b
      have hx0 : 0 < x := by dsimp only [x]; linarith
      have hy0 : 0 < y := by dsimp only [y]; linarith
      have hnorm : (a - 1 / 3) * (a - 1 / 3) + (b - 1 / 3) * (b - 1 / 3) + (c - 1 / 3) * (c - 1 / 3) =
          2 * (x * x + y * y + x * y) := by dsimp only [x, y]; nlinarith
      have hxa : t / 2 - a ≤ (3 * t / 2) * x := by dsimp only [x]; nlinarith
      have hyb : t / 2 - b ≤ (3 * t / 2) * y := by dsimp only [y]; nlinarith
      have hxy : max (c - 1 + t / 2) 0 ≤ (3 * t / 4) * (x + y) := by
        apply max_le _ (by positivity)
        have : c - 1 + t / 2 = t / 2 - (a + b) := by linarith
        rw [this]; dsimp only [x, y]; nlinarith
      have hs1 : (t / 2 - a) * (t / 2 - a) ≤ (9 / 4) * (t * t) * (x * x) := by
        nlinarith [mul_self_le_mul_self (by linarith) hxa]
      have hs2 : (t / 2 - b) * (t / 2 - b) ≤ (9 / 4) * (t * t) * (y * y) := by
        nlinarith [mul_self_le_mul_self (by linarith) hyb]
      have hs3 : max (c - 1 + t / 2) 0 * max (c - 1 + t / 2) 0 ≤ (9 / 16) * (t * t) * ((x + y) * (x + y)) := by
        nlinarith [mul_self_le_mul_self (le_max_right _ _) hxy]
      rw [hnorm]
      nlinarith [mul_self_nonneg t, mul_self_nonneg x, mul_self_nonneg y, mul_pos hx0 hy0]

/-- **Lemma 3 (`lem:step`), Part 1 — Sharp Step-Kernel Mean Bound on `[0, 2/3]`:**
for `t ∈ (0, 2/3]` and every `m ∈ Δ_2`, `meanFunctional (stepKernel t) m ≤ (3/2) t² |M|²`. -/
theorem stepKernel_meanFunctional_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 2 / 3)
    {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional (stepKernel t) m ≤ (3 / 2) * t ^ 2 * normSq (centered m) := by
  have hm0 : ∀ i, 0 ≤ m i := hm.1
  have hsum : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hm.2
  have hm1 : ∀ i, m i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hm0 j) (Finset.mem_univ i)).trans hm.2.le
  have hJ : ∀ i, triangleIntegral (stepKernel t) (2 * m i) =
      (2 * m i * t - t ^ 2 / 2) + 2 * (max (t / 2 - m i) 0) ^ 2 +
        2 * (max (m i - 1 + t / 2) 0) ^ 2 := by
    intro i
    rw [triangleIntegral_stepKernel ht0 ht1 (by linarith [hm0 i]) (by linarith [hm1 i])]
    have h1 : max (t - 2 * m i) 0 = 2 * max (t / 2 - m i) 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
    have h2 : max (2 * m i - (2 - t)) 0 = 2 * max (m i - 1 + t / 2) 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
    rw [h1, h2]; ring
  have hJ23 : triangleIntegral (stepKernel t) (2 / 3) = (2 / 3) * t - t ^ 2 / 2 := by
    rw [triangleIntegral_stepKernel ht0 ht1 (by norm_num) (by norm_num),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hG : meanFunctional (stepKernel t) m =
      (max (t / 2 - m 0) 0) ^ 2 + (max (m 0 - 1 + t / 2) 0) ^ 2 +
      ((max (t / 2 - m 1) 0) ^ 2 + (max (m 1 - 1 + t / 2) 0) ^ 2) +
      ((max (t / 2 - m 2) 0) ^ 2 + (max (m 2 - 1 + t / 2) 0) ^ 2) := by
    unfold meanFunctional
    simp only [Fin.sum_univ_three, hJ, hJ23]
    linear_combination t * hsum
  rw [hG]
  unfold normSq centered
  simp only [Fin.sum_univ_three]
  -- Reduce to ordered triple by `S_3` case split on `(m 0, m 1, m 2)`:
  rcases le_total (m 0) (m 1) with h01 | h10
  · rcases le_total (m 1) (m 2) with h12 | h21
    · exact step_quadratic_ordered ht0 ht1 (hm0 0) h01 h12 hsum
    · rcases le_total (m 0) (m 2) with h02 | h20
      · have := step_quadratic_ordered ht0 ht1 (hm0 0) h02 h21 (by linarith)
        linarith
      · have := step_quadratic_ordered ht0 ht1 (hm0 2) h20 h01 (by linarith)
        linarith
  · rcases le_total (m 0) (m 2) with h02 | h20
    · have := step_quadratic_ordered ht0 ht1 (hm0 1) h10 h02 (by linarith)
      linarith
    · rcases le_total (m 1) (m 2) with h12 | h21
      · have := step_quadratic_ordered ht0 ht1 (hm0 1) h12 h20 (by linarith)
        linarith
      · have := step_quadratic_ordered ht0 ht1 (hm0 2) h21 h10 (by linarith)
        linarith

/-- **Lemma 3 (`lem:step`), Part 2 — Integration over step kernels (layer-cake via FTC):**
for any continuous function `r` on `[0, 2]` symmetric around `1` (`r (2 - w) = r w`),
vanishing on `[2/3, 4/3]`, and `C¹` on `[0, 2/3]` with continuous derivative `r' ≤ 0` and `r (2/3) = 0`:
`meanFunctional r m ≤ (3 ∫_0^{2/3} w r(w) dw) * normSq (centered m)`. -/
theorem trunc_meanFunctional_le_of_deriv {r g r' : ℝ → ℝ}
    (hr_sym : ∀ w ∈ Icc (0 : ℝ) 2, r (2 - w) = r w)
    (hr_zero : ∀ w ∈ Icc (2 / 3 : ℝ) (4 / 3), r w = 0)
    (hr_eq : ∀ t ∈ Icc (0 : ℝ) (2 / 3), r t = g t)
    (hg_deriv : ∀ t ∈ Icc (0 : ℝ) (2 / 3), HasDerivAt g (r' t) t)
    (hr'_cont : ContinuousOn r' (Icc (0 : ℝ) (2 / 3)))
    (hr'_nonpos : ∀ t ∈ Icc (0 : ℝ) (2 / 3), r' t ≤ 0)
    {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional r m ≤ (3 * ∫ w in (0 : ℝ)..(2 / 3), w * r w) * normSq (centered m) := by
  have hr23 : r (2 / 3) = 0 := hr_zero (2 / 3) ⟨le_refl _, by norm_num⟩
  have hg23 : g (2 / 3) = 0 := by rw [← hr_eq (2 / 3) ⟨by norm_num, le_refl _⟩, hr23]
  -- Step 1: Layer-cake representation `r w = ∫ t in 0..(2/3), (-r' t) * stepKernel t w` for `w ∈ [0, 2]`:
  have hlayer : ∀ w ∈ Icc (0 : ℝ) 2, r w = ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * stepKernel t w := by
    intro w hw
    rcases le_or_gt w (2 / 3) with hw1 | hw1
    · -- `w ∈ [0, 2/3]`: `stepKernel t w = 1` iff `w ≤ t`, so integral is `∫ t in w..(2/3), (-r' t) = r w - r(2/3) = r w`
      have hsplit1 : IntervalIntegrable (fun t => (-r' t) * stepKernel t w) volume 0 w := by
        apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        have hne : ∀ᵐ t ∂(volume.restrict (uIoc 0 w)), t ≠ w :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with t ht htw
        rw [uIoc_of_le hw.1] at ht
        have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
          push Not; exact ⟨lt_of_le_of_ne ht.2 htw, by linarith [ht.2, hw1]⟩
        rw [stepKernel, if_neg hnot, mul_zero]
      have hsplit2 : IntervalIntegrable (fun t => (-r' t) * stepKernel t w) volume w (2 / 3) := by
        have hc : ContinuousOn (fun t => -r' t) (Icc w (2 / 3)) :=
          hr'_cont.neg.mono (Icc_subset_Icc hw.1 (le_refl _))
        apply (hc.intervalIntegrable_of_Icc hw1).congr_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le hw1] at ht
        rw [stepKernel, if_pos (Or.inl ht.1.le), mul_one]
      rw [← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2]
      have hi1 : ∫ t in (0 : ℝ)..w, (-r' t) * stepKernel t w = 0 := by
        have hc : ∀ᵐ t ∂volume, t ∈ uIoc 0 w → (-r' t) * stepKernel t w = 0 := by
          have hne : ∀ᵐ t ∂volume, t ≠ w := by rw [ae_iff]; simp [Real.volume_singleton]
          filter_upwards [hne] with t htw ht
          rw [uIoc_of_le hw.1] at ht
          have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
            push Not; exact ⟨lt_of_le_of_ne ht.2 htw, by linarith [ht.2, hw1]⟩
          rw [stepKernel, if_neg hnot, mul_zero]
        rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
      have hi2 : ∫ t in w..(2 / 3), (-r' t) * stepKernel t w = r w := by
        have hc : ∀ t ∈ uIcc w (2 / 3), (-r' t) * stepKernel t w = -r' t := by
          intro t ht; rw [uIcc_of_le hw1] at ht; rw [stepKernel, if_pos (Or.inl ht.1), mul_one]
        rw [intervalIntegral.integral_congr hc]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -g t) (f' := fun t => -r' t)
          (fun t ht => by
            rw [uIcc_of_le hw1] at ht
            exact (hg_deriv t ⟨hw.1.trans ht.1, ht.2⟩).neg)
          (hr'_cont.neg.mono (Icc_subset_Icc hw.1 (le_refl _)) |>.intervalIntegrable_of_Icc hw1)
        rw [hftc, hg23, hr_eq w ⟨hw.1, hw1⟩]; ring
      rw [hi1, hi2, zero_add]
    · rcases le_or_gt w (4 / 3) with hw2 | hw2
      · -- `w ∈ (2/3, 4/3]`: `r w = 0` and `stepKernel t w = 0` for all `t ∈ [0, 2/3]`
        rw [hr_zero w ⟨hw1.le, hw2⟩]
        symm
        have hc : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (2 / 3) → (-r' t) * stepKernel t w = 0 := by
          have hne : ∀ᵐ t ∂volume, t ≠ 2 - w := by rw [ae_iff]; simp [Real.volume_singleton]
          filter_upwards [hne] with t htne ht
          rw [uIoc_of_le (by norm_num)] at ht
          have hnot : ¬ (w ≤ t ∨ 2 - t ≤ w) := by
            push Not; exact ⟨by linarith [ht.2], lt_of_le_of_ne (by linarith [ht.2]) (by intro h; apply htne; linarith)⟩
          rw [stepKernel, if_neg hnot, mul_zero]
        rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
      · -- `w ∈ (4/3, 2]`: reduce by symmetry to `w' = 2 - w ∈ [0, 2/3]`
        set w' := 2 - w
        have hw'0 : 0 ≤ w' := by dsimp only [w']; linarith [hw.2]
        have hw'1 : w' ≤ 2 / 3 := by dsimp only [w']; linarith
        have hsym_eq : r w = r w' := by
          have := hr_sym w' ⟨hw'0, by linarith⟩
          have h2w' : 2 - w' = w := by dsimp only [w']; ring
          rw [h2w'] at this
          exact this
        rw [hsym_eq]
        have hstep_eq : ∀ t ∈ uIcc (0 : ℝ) (2 / 3), stepKernel t w = stepKernel t w' := by
          intro t _
          dsimp only [stepKernel, w']
          have : (w ≤ t ∨ 2 - t ≤ w) ↔ (2 - w ≤ t ∨ 2 - t ≤ 2 - w) := by
            constructor <;> intro h <;> rcases h with h | h <;> [right; left; right; left] <;> linarith
          simp only [this]
        rw [intervalIntegral.integral_congr fun t ht => by rw [hstep_eq t ht]]
        have hsplit1 : IntervalIntegrable (fun t => (-r' t) * stepKernel t w') volume 0 w' := by
          apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          have hne : ∀ᵐ t ∂(volume.restrict (uIoc 0 w')), t ≠ w' :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with t ht htw
          rw [uIoc_of_le hw'0] at ht
          have hnot : ¬ (w' ≤ t ∨ 2 - t ≤ w') := by
            push Not; exact ⟨lt_of_le_of_ne ht.2 htw, by linarith [ht.2, hw'1]⟩
          rw [stepKernel, if_neg hnot, mul_zero]
        have hsplit2 : IntervalIntegrable (fun t => (-r' t) * stepKernel t w') volume w' (2 / 3) := by
          have hc : ContinuousOn (fun t => -r' t) (Icc w' (2 / 3)) :=
            hr'_cont.neg.mono (Icc_subset_Icc hw'0 (le_refl _))
          apply (hc.intervalIntegrable_of_Icc hw'1).congr_ae
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le hw'1] at ht
          rw [stepKernel, if_pos (Or.inl ht.1.le), mul_one]
        rw [← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2]
        have hi1 : ∫ t in (0 : ℝ)..w', (-r' t) * stepKernel t w' = 0 := by
          have hc : ∀ᵐ t ∂volume, t ∈ uIoc 0 w' → (-r' t) * stepKernel t w' = 0 := by
            have hne : ∀ᵐ t ∂volume, t ≠ w' := by rw [ae_iff]; simp [Real.volume_singleton]
            filter_upwards [hne] with t htw ht
            rw [uIoc_of_le hw'0] at ht
            have hnot : ¬ (w' ≤ t ∨ 2 - t ≤ w') := by
              push Not; exact ⟨lt_of_le_of_ne ht.2 htw, by linarith [ht.2, hw'1]⟩
            rw [stepKernel, if_neg hnot, mul_zero]
          rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
        have hi2 : ∫ t in w'..(2 / 3), (-r' t) * stepKernel t w' = r w' := by
          have hc : ∀ t ∈ uIcc w' (2 / 3), (-r' t) * stepKernel t w' = -r' t := by
            intro t ht; rw [uIcc_of_le hw'1] at ht; rw [stepKernel, if_pos (Or.inl ht.1), mul_one]
          rw [intervalIntegral.integral_congr hc]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => -g t) (f' := fun t => -r' t)
            (fun t ht => by
              rw [uIcc_of_le hw'1] at ht
              exact (hg_deriv t ⟨hw'0.trans ht.1, ht.2⟩).neg)
            (hr'_cont.neg.mono (Icc_subset_Icc hw'0 (le_refl _)) |>.intervalIntegrable_of_Icc hw'1)
          rw [hftc, hg23, hr_eq w' ⟨hw'0, hw'1⟩]; ring
        rw [hi1, hi2, zero_add]
  -- Step 2: Fubini for `triangleIntegral r s = ∫ t in 0..(2/3), (-r' t) * triangleIntegral (stepKernel t) s`!
  have hJ_fubini : ∀ s ∈ Icc (0 : ℝ) 2,
      triangleIntegral r s = ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * triangleIntegral (stepKernel t) s := by
    intro s hs
    unfold triangleIntegral
    have hcongr : ∀ w ∈ uIcc 0 s, (s - w) * r w =
        ∫ t in (0 : ℝ)..(2 / 3), (s - w) * ((-r' t) * stepKernel t w) := by
      intro w hw
      rw [uIcc_of_le hs.1] at hw
      rw [hlayer w ⟨hw.1, hw.2.trans hs.2⟩, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr hcongr]
    -- Convert to Bochner integrals over `Ioc 0 s × Ioc 0 (2/3)` and apply `integral_integral_swap`
    rw [intervalIntegral.integral_of_le hs.1]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hint_prod : Integrable (Function.uncurry fun w t : ℝ => (s - w) * ((-r' t) * stepKernel t w))
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 (2 / 3)))) := by
      -- Bounded measurable function on finite-measure rectangle `[0, s] × [0, 2/3]`!
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr'_cont
      have hM0 : 0 ≤ M := by
        have := hM 0 ⟨le_refl _, by norm_num⟩
        exact le_trans (norm_nonneg _) this
      have hmeas_r' : AEStronglyMeasurable (fun p : ℝ × ℝ => -r' p.2)
          ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 (2 / 3)))) := by
        have h1 : AEStronglyMeasurable (fun t : ℝ => -r' t) (volume.restrict (Ioc 0 (2 / 3))) :=
          (hr'_cont.neg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        exact h1.comp_snd
      have hmeas_step : Measurable (fun p : ℝ × ℝ => stepKernel p.2 p.1) := by
        unfold stepKernel
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∨ 2 - p.2 ≤ p.1} :=
          (measurableSet_le measurable_fst measurable_snd).union
            (measurableSet_le (measurable_const.sub measurable_snd) measurable_fst)
        exact Measurable.ite hset measurable_const measurable_const
      have haesm : AEStronglyMeasurable
          (Function.uncurry fun w t : ℝ => (s - w) * ((-r' t) * stepKernel t w))
          ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 (2 / 3)))) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => s - p.1)
            ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 (2 / 3)))) :=
          (continuous_const.sub continuous_fst).aestronglyMeasurable
        exact h1.mul (hmeas_r'.mul hmeas_step.aestronglyMeasurable)
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) (2 / 3)))) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) s)) := ⟨by simp [Real.volume_Ioc]⟩
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 / 3))) := ⟨by simp [Real.volume_Ioc]⟩
        infer_instance
      refine Integrable.of_bound haesm (2 * M) ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) (2 / 3)))),
          p.1 ∈ Ioc (0 : ℝ) s ∧ p.2 ∈ Ioc (0 : ℝ) (2 / 3) := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with p ⟨hw, ht⟩
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_neg]
      have hsw : |s - p.1| ≤ 2 := by rw [abs_of_nonneg (by linarith [hw.2])]; linarith [hw.1, hs.2]
      have hr'b : |r' p.2| ≤ M := by simpa [Real.norm_eq_abs] using hM p.2 ⟨ht.1.le, ht.2⟩
      have hst : |stepKernel p.2 p.1| ≤ 1 := by
        unfold stepKernel; split_ifs <;> norm_num
      calc |s - p.1| * (|r' p.2| * |stepKernel p.2 p.1|)
          ≤ 2 * (M * 1) := mul_le_mul hsw (mul_le_mul hr'b hst (abs_nonneg _) hM0) (by positivity) (by norm_num)
        _ = 2 * M := by ring
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [intervalIntegral.integral_of_le hs.1, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => by ring
  -- Step 3: Integrate `meanFunctional (stepKernel t) m ≤ (3/2) t² |M|²` against `(-r' t) ≥ 0`
  have hm0 : ∀ i, 0 ≤ m i := hm.1
  have hm1 : ∀ i, m i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hm0 j) (Finset.mem_univ i)).trans hm.2.le
  have hint_J : ∀ s ∈ Icc (0 : ℝ) 2,
      IntervalIntegrable (fun t => (-r' t) * triangleIntegral (stepKernel t) s) volume 0 (2 / 3) := by
    intro s hs
    have hcont_J : ContinuousOn (fun t => (-r' t) * ((s * t - t ^ 2 / 2) +
        (1 / 2) * (max (t - s) 0) ^ 2 + (1 / 2) * (max (s - (2 - t)) 0) ^ 2)) (Icc 0 (2 / 3)) :=
      hr'_cont.neg.mul (by fun_prop)
    refine (hcont_J.intervalIntegrable_of_Icc (by norm_num)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [triangleIntegral_stepKernel ht.1 ht.2 hs.1 hs.2]
  have hi0 := hint_J (2 * m 0) ⟨by linarith [hm0 0], by linarith [hm1 0]⟩
  have hi1 := hint_J (2 * m 1) ⟨by linarith [hm0 1], by linarith [hm1 1]⟩
  have hi2 := hint_J (2 * m 2) ⟨by linarith [hm0 2], by linarith [hm1 2]⟩
  have hi23 := hint_J (2 / 3) ⟨by norm_num, by norm_num⟩
  have hG_eq : meanFunctional r m =
      ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * meanFunctional (stepKernel t) m := by
    unfold meanFunctional
    rw [hJ_fubini (2 / 3) ⟨by norm_num, by norm_num⟩]
    have hJi : ∀ i : Fin 3, triangleIntegral r (2 * m i) =
        ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * triangleIntegral (stepKernel t) (2 * m i) :=
      fun i => hJ_fubini (2 * m i) ⟨by linarith [hm0 i], by linarith [hm1 i]⟩
    simp_rw [hJi]
    simp only [Fin.sum_univ_three]
    rw [← intervalIntegral.integral_add hi0 hi1, ← intervalIntegral.integral_add (hi0.add hi1) hi2,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hi0.add hi1).add hi2 |>.const_mul _) (hi23.const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hG_eq]
  have hint_L : IntervalIntegrable (fun t => (-r' t) * meanFunctional (stepKernel t) m) volume 0 (2 / 3) := by
    have hcomb := (((hi0.add hi1).add hi2).const_mul (1 / 2 : ℝ)).sub (hi23.const_mul (3 / 2 : ℝ))
    refine hcomb.congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold meanFunctional
    simp only [Fin.sum_univ_three]
    ring
  have hint_R : IntervalIntegrable (fun t => (-r' t) * ((3 / 2) * t ^ 2 * normSq (centered m))) volume 0 (2 / 3) :=
    (hr'_cont.neg.mul (by fun_prop)).intervalIntegrable_of_Icc (by norm_num)
  have hle : ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * meanFunctional (stepKernel t) m ≤
      ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * ((3 / 2) * t ^ 2 * normSq (centered m)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_mono_on hint_L.1 hint_R.1 measurableSet_Ioc
    intro t ht
    have hr'0 : 0 ≤ -r' t := neg_nonneg.mpr (hr'_nonpos t ⟨ht.1.le, ht.2⟩)
    exact mul_le_mul_of_nonneg_left (stepKernel_meanFunctional_le ht.1 ht.2 hm) hr'0
  -- Step 4: Integration by parts `∫_0^{2/3} (-r' t) * (3/2) t² dt = 3 ∫_0^{2/3} t r(t) dt`!
  have hibp : ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * ((3 / 2) * t ^ 2) =
      3 * ∫ w in (0 : ℝ)..(2 / 3), w * r w := by
    have hderiv_prod : ∀ t ∈ uIcc (0 : ℝ) (2 / 3),
        HasDerivAt (fun x : ℝ => -((3 / 2) * x ^ 2 * g x))
          ((-r' t) * ((3 / 2) * t ^ 2) - 3 * (t * g t)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hd1 : HasDerivAt (fun x : ℝ => (3 / 2) * x ^ 2) (3 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
        convert h using 1; ring
      have hd2 := (hd1.fun_mul (hg_deriv t ht)).fun_neg
      convert hd2 using 1; ring
    have hg_cont : ContinuousOn g (Icc 0 (2 / 3)) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable (fun t => (-r' t) * ((3 / 2) * t ^ 2)) volume 0 (2 / 3) :=
      (hr'_cont.neg.mul (by fun_prop)).intervalIntegrable_of_Icc (by norm_num)
    have hint2 : IntervalIntegrable (fun t => 3 * (t * g t)) volume 0 (2 / 3) :=
      ((continuousOn_const.mul (continuousOn_id.mul hg_cont))).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    simp only [hg23, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, neg_zero, sub_self] at hftc
    have hcongr_rg : ∫ w in (0 : ℝ)..(2 / 3), w * g w = ∫ w in (0 : ℝ)..(2 / 3), w * r w := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le (by norm_num)] at hw
      rw [hr_eq w hw]
    rw [hcongr_rg] at hftc
    linarith
  have hR_eq : ∫ t in (0 : ℝ)..(2 / 3), (-r' t) * ((3 / 2) * t ^ 2 * normSq (centered m)) =
      (3 * ∫ w in (0 : ℝ)..(2 / 3), w * r w) * normSq (centered m) := by
    have hc : ∀ t : ℝ, (-r' t) * ((3 / 2) * t ^ 2 * normSq (centered m)) =
        ((-r' t) * ((3 / 2) * t ^ 2)) * normSq (centered m) := fun t => by ring
    simp_rw [hc, intervalIntegral.integral_mul_const, hibp]
  linarith

/-! ## Section 2: Full Theorem 1 (`thm:secant`) — Decoupled Secant Angular Inequality for all `a ≥ 0` -/

/-- Exact integral `3 ∫_0^{2/3} w cos(π w) dw = √3 / π - 9 / (2 π²)`. -/
theorem three_mul_integral_w_cos :
    3 * ∫ w in (0 : ℝ)..(2 / 3), w * cosineKernel w = sqrt 3 / π - 9 / (2 * π ^ 2) := by
  have hpi : π ≠ 0 := pi_ne_zero
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) (2 / 3),
      HasDerivAt (fun x : ℝ => x * sin (π * x) / π + cos (π * x) / π ^ 2) (w * cosineKernel w) w := by
    intro w _
    have h1 : HasDerivAt (fun x : ℝ => x * sin (π * x) / π) (sin (π * w) / π + w * cos (π * w)) w := by
      have hs : HasDerivAt (fun x : ℝ => sin (π * x)) (cos (π * w) * π) w := by
        have := ((hasDerivAt_id' w).const_mul π).sin
        convert this using 1; ring
      have hm := (hasDerivAt_id' w).fun_mul hs
      have hd := hm.div_const π
      convert hd using 1; field_simp [hpi]
    have h2 : HasDerivAt (fun x : ℝ => cos (π * x) / π ^ 2) (-(sin (π * w) / π)) w := by
      have hc : HasDerivAt (fun x : ℝ => cos (π * x)) (-sin (π * w) * π) w := by
        have := ((hasDerivAt_id' w).const_mul π).cos
        convert this using 1; ring
      have hd := hc.div_const (π ^ 2)
      convert hd using 1; field_simp [hpi]
    have hadd := h1.fun_add h2
    convert hadd using 1; unfold cosineKernel; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have hsin23 : sin (π * (2 / 3)) = sqrt 3 / 2 := by
    rw [show π * (2 / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos23 : cos (π * (2 / 3)) = -1 / 2 := by
    rw [show π * (2 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  simp only [mul_zero, sin_zero, zero_div, cos_zero, zero_add, hsin23, hcos23]
  field_simp [hpi]; ring

/-- Mean functional of the constant kernel `1` equals `normSq (centered m)`. -/
theorem meanFunctional_one {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional (fun _ => 1) m = normSq (centered m) := by
  have hJ : ∀ s : ℝ, triangleIntegral (fun _ => 1) s = s ^ 2 / 2 := fun s => by
    unfold triangleIntegral
    simp only [mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ => s) (g := fun w => w)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp; ring
  have hsum : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hm.2
  unfold meanFunctional normSq centered
  simp only [Fin.sum_univ_three, hJ]
  linear_combination (2 / 3 : ℝ) * hsum

/-- **Theorem 1 (`thm:secant`) — Mean functional bound `cG_{e^{a c}}(m) ≤ A_sec(a) |M|²` for all `a ≥ 0`:** -/
theorem meanFunctional_exponential_le {a : ℝ} (ha : 0 ≤ a)
    {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional (exponentialKernel a) m ≤ secantCoefficient a * normSq (centered m) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hker : exponentialKernel 0 = fun _ => 1 := by ext x; simp [exponentialKernel]
    have hA : secantCoefficient 0 = 1 := by
      unfold secantCoefficient
      simp only [hker, mul_one, integral_id, neg_zero, zero_div, exp_zero]; ring
    rw [hker, hA, one_mul, meanFunctional_one hm]
  · -- Positive parameter `a > 0`: `ψ(w) = max(φ(cos(π w)), 0)` and `q(w) = max(-φ(cos(π w)), 0)`!
    let ψ : ℝ → ℝ := fun w => max (secantResidual a (cosineKernel w)) 0
    let qk : ℝ → ℝ := fun w => max (-secantResidual a (cosineKernel w)) 0
    have hψ_cont : Continuous ψ := by dsimp only [ψ, secantResidual, cosineKernel]; fun_prop
    have hqk_cont : Continuous qk := by dsimp only [qk, secantResidual, cosineKernel]; fun_prop
    have hdecomp : ∀ w : ℝ,
        exponentialKernel a w =
          exp (-a) + secantSlope a * (1 + cosineKernel w) + ψ w - qk w := by
      intro w
      dsimp only [ψ, qk]
      have hmax : max (secantResidual a (cosineKernel w)) 0 - max (-secantResidual a (cosineKernel w)) 0 =
          secantResidual a (cosineKernel w) := by
        rcases le_total 0 (secantResidual a (cosineKernel w)) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hsec : secantResidual a (cosineKernel w) =
          exponentialKernel a w - exp (-a) - secantSlope a * (1 + cosineKernel w) := rfl
      linarith
    have hcos_ge_on : ∀ t ∈ Icc (0 : ℝ) (2 / 3), -1 / 2 ≤ cosineKernel t := by
      intro t ht
      unfold cosineKernel
      have h1 : cos (π * (2 / 3)) ≤ cos (π * t) :=
        antitoneOn_cos ⟨mul_nonneg pi_pos.le ht.1, by nlinarith [pi_pos, ht.2]⟩
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ (mul_le_mul_of_nonneg_left ht.2 pi_pos.le)
      have h2 : cos (π * (2 / 3)) = -1 / 2 := by
        rw [show π * (2 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      linarith
    have hcos_le_mid : ∀ w ∈ Icc (2 / 3 : ℝ) (4 / 3), cosineKernel w ≤ -1 / 2 := by
      intro w hw
      unfold cosineKernel
      have h2 : cos (π * (2 / 3)) = -1 / 2 := by
        rw [show π * (2 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      rcases le_total w 1 with hw1 | hw1
      · have h1 : cos (π * w) ≤ cos (π * (2 / 3)) :=
          antitoneOn_cos ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
            ⟨by nlinarith [pi_pos, hw.1], by nlinarith [pi_pos]⟩ (mul_le_mul_of_nonneg_left hw.1 pi_pos.le)
        linarith
      · have hsym : cos (π * w) = cos (π * (2 - w)) := by
          rw [show π * (2 - w) = 2 * π - π * w by ring, Real.cos_two_pi_sub]
        rw [hsym]
        have h1 : cos (π * (2 - w)) ≤ cos (π * (2 / 3)) :=
          antitoneOn_cos ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
            ⟨by nlinarith [pi_pos, hw.2], by nlinarith [pi_pos]⟩ (mul_le_mul_of_nonneg_left (by linarith [hw.2]) pi_pos.le)
        linarith
    have hψ_sym : ∀ w ∈ Icc (0 : ℝ) 2, ψ (2 - w) = ψ w := by
      intro w _
      dsimp only [ψ]; unfold cosineKernel
      rw [show π * (2 - w) = 2 * π - π * w by ring, Real.cos_two_pi_sub]
    have hψ_zero : ∀ w ∈ Icc (2 / 3 : ℝ) (4 / 3), ψ w = 0 := by
      intro w hw
      dsimp only [ψ]
      exact max_eq_right (secant_residual_nonpos a (cosineKernel w) (neg_one_le_cos _) (hcos_le_mid w hw))
    have hψ_eq_on : ∀ t ∈ Icc (0 : ℝ) (2 / 3), ψ t = secantResidual a (cosineKernel t) := by
      intro t ht
      dsimp only [ψ]
      have hge := hcos_ge_on t ht
      have h0 : 0 ≤ secantResidual a (cosineKernel t) := by
        rw [← secantResidual_at_right a]
        exact (secant_residual_strictMono ha_pos).monotoneOn (by norm_num) hge hge
      exact max_eq_left h0
    let ψ' : ℝ → ℝ := fun w => (-π * sin (π * w)) * (a * exp (a * cosineKernel w) - secantSlope a)
    have hψ_deriv_raw : ∀ t : ℝ, HasDerivAt (fun x => secantResidual a (cosineKernel x)) (ψ' t) t := by
      intro t
      have h1 : HasDerivAt cosineKernel (-π * sin (π * t)) t := by
        unfold cosineKernel
        have := ((hasDerivAt_id' t).const_mul π).cos
        convert this using 1; ring
      have h2 : HasDerivAt (secantResidual a) (a * exp (a * cosineKernel t) - secantSlope a) (cosineKernel t) := by
        have h := (((hasDerivAt_id (cosineKernel t)).const_mul a).exp.sub_const (exp (-a))).sub
          (((hasDerivAt_id (cosineKernel t)).const_add 1).const_mul (secantSlope a))
        convert h using 1
        · ext s; unfold secantResidual; simp only [Pi.sub_apply, id_eq]
        · simp [mul_comm]
      have hc := h2.comp t h1
      have hderiv_eq : (a * exp (a * cosineKernel t) - secantSlope a) * (-π * sin (π * t)) = ψ' t := by
        dsimp only [ψ']; ring
      rw [hderiv_eq] at hc
      exact hc
    have hψ'_cont : ContinuousOn ψ' (Icc (0 : ℝ) (2 / 3)) := by
      dsimp only [ψ', cosineKernel]; fun_prop
    have hψ'_nonpos : ∀ t ∈ Icc (0 : ℝ) (2 / 3), ψ' t ≤ 0 := by
      intro t ht
      dsimp only [ψ']
      have hsin : 0 ≤ sin (π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le ht.1) (by nlinarith [pi_pos, ht.2])
      have hpos : 0 < a * exp (a * cosineKernel t) - secantSlope a := by
        have h := secant_residual_positive_derivative ha_pos (hcos_ge_on t ht)
        have hd : HasDerivAt (secantResidual a) (a * exp (a * cosineKernel t) - secantSlope a) (cosineKernel t) := by
          have h' := (((hasDerivAt_id (cosineKernel t)).const_mul a).exp.sub_const (exp (-a))).sub
            (((hasDerivAt_id (cosineKernel t)).const_add 1).const_mul (secantSlope a))
          convert h' using 1
          · ext s; unfold secantResidual; simp only [Pi.sub_apply, id_eq]
          · simp [mul_comm]
        rwa [hd.deriv] at h
      have hneg : -π * sin (π * t) ≤ 0 := by nlinarith [pi_pos]
      exact mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    have hψ_bound : meanFunctional ψ m ≤ (3 * ∫ w in (0 : ℝ)..(2 / 3), w * ψ w) * normSq (centered m) :=
      trunc_meanFunctional_le_of_deriv hψ_sym hψ_zero hψ_eq_on (fun t _ => hψ_deriv_raw t) hψ'_cont hψ'_nonpos hm
    -- `meanFunctional qk m ≥ 0`:
    have hqk_J23 : triangleIntegral qk (2 / 3) = 0 := by
      unfold triangleIntegral
      have hc : ∀ w ∈ uIcc (0 : ℝ) (2 / 3), (2 / 3 - w) * qk w = 0 := by
        intro w hw
        rw [uIcc_of_le (by norm_num)] at hw
        have hge := hcos_ge_on w hw
        have h0 : 0 ≤ secantResidual a (cosineKernel w) := by
          rw [← secantResidual_at_right a]
          exact (secant_residual_strictMono ha_pos).monotoneOn (by norm_num) hge hge
        have : qk w = 0 := max_eq_right (by linarith)
        rw [this, mul_zero]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hqk_mean_nonneg : 0 ≤ meanFunctional qk m := by
      unfold meanFunctional
      rw [hqk_J23, mul_zero, sub_zero]
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg; intro i _
      unfold triangleIntegral
      apply intervalIntegral.integral_nonneg (by linarith [hm.1 i])
      intro w hw
      exact mul_nonneg (by linarith [hw.2]) (le_max_right _ _)
    -- Linearity of `meanFunctional` for `hdecomp`:
    have hJ_lin : ∀ s : ℝ, triangleIntegral (exponentialKernel a) s =
        (exp (-a) + secantSlope a) * triangleIntegral (fun _ => 1) s +
        secantSlope a * triangleIntegral cosineKernel s +
        triangleIntegral ψ s - triangleIntegral qk s := by
      intro s
      unfold triangleIntegral
      have hi_1 : IntervalIntegrable (fun w => (s - w) * ((exp (-a) + secantSlope a) * 1)) volume 0 s :=
        (by fun_prop : Continuous _).intervalIntegrable 0 s
      have hi_c : IntervalIntegrable (fun w => (s - w) * (secantSlope a * cosineKernel w)) volume 0 s :=
        (by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable 0 s
      have hi_ψ : IntervalIntegrable (fun w => (s - w) * ψ w) volume 0 s :=
        ((continuous_const.sub continuous_id).mul hψ_cont).intervalIntegrable 0 s
      have hi_q : IntervalIntegrable (fun w => (s - w) * qk w) volume 0 s :=
        ((continuous_const.sub continuous_id).mul hqk_cont).intervalIntegrable 0 s
      have hc : ∀ w : ℝ, (s - w) * exponentialKernel a w =
          (s - w) * ((exp (-a) + secantSlope a) * 1) +
          (s - w) * (secantSlope a * cosineKernel w) +
          (s - w) * ψ w - (s - w) * qk w := fun w => by rw [hdecomp w]; ring
      simp_rw [hc]
      rw [intervalIntegral.integral_sub ((hi_1.add hi_c).add hi_ψ) hi_q,
        intervalIntegral.integral_add (hi_1.add hi_c) hi_ψ,
        intervalIntegral.integral_add hi_1 hi_c]
      have h1 : ∫ w in (0 : ℝ)..s, (s - w) * ((exp (-a) + secantSlope a) * 1) =
          (exp (-a) + secantSlope a) * ∫ w in (0 : ℝ)..s, (s - w) * 1 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      have h2 : ∫ w in (0 : ℝ)..s, (s - w) * (secantSlope a * cosineKernel w) =
          secantSlope a * ∫ w in (0 : ℝ)..s, (s - w) * cosineKernel w := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by ring
      rw [h1, h2]
    have hmean_lin : meanFunctional (exponentialKernel a) m =
        (exp (-a) + secantSlope a) * meanFunctional (fun _ => 1) m +
        secantSlope a * meanFunctional cosineKernel m +
        meanFunctional ψ m - meanFunctional qk m := by
      unfold meanFunctional
      simp only [Fin.sum_univ_three, hJ_lin]
      ring
    -- Evaluate `3 * ∫ w in 0..(2/3), w * ψ w`:
    have hψ_int : 3 * ∫ w in (0 : ℝ)..(2 / 3), w * ψ w =
        3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) -
          (2 / 3) * (exp (-a) + secantSlope a) -
          secantSlope a * (sqrt 3 / π - 9 / (2 * π ^ 2)) := by
      have hcongr : ∀ w ∈ uIcc (0 : ℝ) (2 / 3), w * ψ w =
          w * exponentialKernel a w - (exp (-a) + secantSlope a) * w - secantSlope a * (w * cosineKernel w) := by
        intro w hw
        rw [uIcc_of_le (by norm_num)] at hw
        rw [hψ_eq_on w hw]; unfold secantResidual exponentialKernel; ring
      rw [intervalIntegral.integral_congr hcongr]
      have hi1 : IntervalIntegrable (fun w => w * exponentialKernel a w) volume 0 (2 / 3) :=
        (by unfold exponentialKernel cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun w => (exp (-a) + secantSlope a) * w) volume 0 (2 / 3) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun w => secantSlope a * (w * cosineKernel w)) volume 0 (2 / 3) :=
        (by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
      have hcos := three_mul_integral_w_cos
      linear_combination -secantSlope a * hcos
    have hμ_pos : 0 < secantSlope a := by
      unfold secantSlope
      have : exp (-a) < exp (-a / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hcos_bound := meanFunctional_cosine_le m hm
    have h1_eq := meanFunctional_one hm
    have hcoeff_id : (exp (-a) + secantSlope a) + secantSlope a * (-(3 / (2 * π ^ 2))) +
        (3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) -
          (2 / 3) * (exp (-a) + secantSlope a) -
          secantSlope a * (sqrt 3 / π - 9 / (2 * π ^ 2))) = secantCoefficient a := by
      unfold secantCoefficient secantConstant secantSlope
      ring
    rw [hmean_lin, h1_eq]
    have hstep1 : secantSlope a * meanFunctional cosineKernel m ≤
        secantSlope a * (-(3 / (2 * π ^ 2)) * normSq (centered m)) :=
      mul_le_mul_of_nonneg_left hcos_bound hμ_pos.le
    rw [hψ_int] at hψ_bound
    have hcomb : (exp (-a) + secantSlope a) * normSq (centered m) +
        secantSlope a * (-(3 / (2 * π ^ 2)) * normSq (centered m)) +
        (3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) -
          (2 / 3) * (exp (-a) + secantSlope a) -
          secantSlope a * (sqrt 3 / π - 9 / (2 * π ^ 2))) * normSq (centered m) =
        secantCoefficient a * normSq (centered m) := by
      rw [← hcoeff_id]; ring
    linarith

/-- **Theorem 1 (`thm:secant`), Equation `(eq:secant-md)`:**
for EVERY `a ≥ 0` and all probability triples `p, q ∈ Δ_2`,
`∑_i L_{e^{a c}}(p_i, q_i) - 3 L_{e^{a c}}(1/3, 1/3) ≤ A_sec(a) |M|² - B_ex(a) |δ|²`. -/
theorem decoupled_secant_angular_md {a : ℝ} (ha : 0 ≤ a)
    {p q : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (hq : q ∈ stdSimplex ℝ (Fin 3)) :
    arcExcess (exponentialKernel a) p q ≤
      secantCoefficient a * normSq (centered (midpoint p q)) -
        differenceCoefficient (exponentialKernel a) * normSq (halfDifference p q) := by
  have heven : Function.Even (exponentialKernel a) := fun x => by
    unfold exponentialKernel cosineKernel; simp [Real.cos_neg]
  have hcont : Continuous (exponentialKernel a) := by
    unfold exponentialKernel cosineKernel; fun_prop
  have hdec := arcExcess_decouple (fun u v => hcont.intervalIntegrable u v) heven p q
  have hm_mem : midpoint p q ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => by unfold midpoint; linarith [hp.1 i, hq.1 i], ?_⟩
    unfold midpoint
    have hP := hp.2; have hQ := hq.2
    simp only [Fin.sum_univ_three] at hP hQ ⊢; linarith
  have hδ_le : ∀ i : Fin 3, |halfDifference p q i| ≤ 1 / 2 := by
    intro i
    have hp0 := hp.1 i; have hq0 := hq.1 i
    have hp1 : p i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2.le
    have hq1 : q i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)).trans hq.2.le
    unfold halfDifference
    rw [abs_le]; constructor <;> linarith
  have hmean := meanFunctional_exponential_le ha hm_mem
  have hdiff := exponential_difference_ge ha (halfDifference p q) hδ_le
  linarith

/-- Cross coefficient `T_sec(a) = (A_sec(a) + B_ex(a)) / 2` and diagonal coefficient
`W_sec(a) = (B_ex(a) - A_sec(a)) / 4`. -/
noncomputable def crossCoefficient (a : ℝ) : ℝ :=
  (secantCoefficient a + differenceCoefficient (exponentialKernel a)) / 2

noncomputable def diagCoefficient (a : ℝ) : ℝ :=
  (differenceCoefficient (exponentialKernel a) - secantCoefficient a) / 4

/-- **Theorem 1 (`thm:secant`), Equation `(eq:secant-XY)`:**
in terms of `X = p - (1/3) 1` and `Y = q - (1/3) 1`,
`arcExcess (exponentialKernel a) p q ≤ T_sec(a) (X · Y) - W_sec(a) (|X|² + |Y|²)`. -/
theorem decoupled_secant_angular_XY {a : ℝ} (ha : 0 ≤ a)
    {p q : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (hq : q ∈ stdSimplex ℝ (Fin 3)) :
    arcExcess (exponentialKernel a) p q ≤
      crossCoefficient a * dot (centered p) (centered q) -
        diagCoefficient a * (normSq (centered p) + normSq (centered q)) := by
  have hmd := decoupled_secant_angular_md ha hp hq
  have ⟨hpol1, hpol2⟩ := mean_diff_polarization p q
  rw [hpol1, hpol2] at hmd
  unfold crossCoefficient diagCoefficient
  linarith

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

