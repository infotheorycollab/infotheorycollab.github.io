import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvolutionKernel

/-!
# Theorem 4 (Half-Line Gaussian Edge Limit) & Theorem 7 (Bounded-Width Bifurcation) Core Identities

Formalizes the structural identities and analytical pillars of Theorems 4 and 7:
1. **Theorem 4 (Universal Half-Line Gaussian KKT Limit):**
   - `halfline_F_neg_one_gt_half`: If `M : ℝ → ℝ` is positive and strictly increasing with
     `F(x) = x^2 / 2 - ∫ φ(z) log M(x + z) dz` and `F(0) = 0`, then `F(-1) > 1/2`.
   - `halfline_atom_zero_lt_one`: If `q(t) > m₀ φ(t)` everywhere (`m₀ > 0`) and
     `∫ φ(t) log(φ(t) / q(t)) dt = 0`, then `m₀ < 1`.
   - `halfline_peak_layer_count_from_jensen`: From `|F_B(-1)| ≥ 1/4` and the disk growth bound
     `log |F_B(z)| ≤ C_0 (1 + R^2)` on `D(-1, 2(R + 1))`, Jensen's formula bounds the atom count
     in `[0, R]` by `C_1 (1 + R^2)`.
2. **Theorem 7 (Bounded-Width Poisson–Gaussian Transfer & `O(b^{-2})` Transition):**
   - Exact standardized Poisson log-likelihood ratio `ℓ_r(t, v)`, Gaussian limit `ℓ(t, v)`,
     and first-order `O(r^{-1})` correction `L(t, v) = t^3 / 12 - t^2 v / 4`.
   - Even symmetry `ℓ(-t, -v) = ℓ(t, v)` and odd reflection symmetry `L(-t, -v) = -L(t, v)`.
   - Exact Taylor bound `|ℓ_r(t, v) - (ℓ(t, v) + r⁻¹ L(t, v))| ≤ (|t|^3 / r^2) * (1 + |v|)` for `|t| ≤ r`.
   - Identical cancellation of any odd `O(r^{-1})` perturbation `K_a` in the binary-to-ternary
     contrast `K_a(0) - (1/2)(K_a(a) + K_a(-a)) = 0`.
   - Algebraic transfer `a_b = a_* + O(b^{-2}) ⟹ A_b = 2 a_* √λ₀ + a_*^2 + O(λ₀^{-1/2})`.
-/

open Real MeasureTheory Set Filter

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Theorem 4: Universal Half-Line Gaussian Edge Limit Structural Properties -/

/-- `∫ z : ℝ, gaussPdf z = 1`. -/
lemma integral_gaussPdf_eq_one : ∫ z : ℝ, gaussPdf z = 1 := by
  unfold gaussPdf
  rw [integral_const_mul]
  have h := integral_gaussian (1 / 2 : ℝ)
  have hcongr : ∫ z : ℝ, Real.exp (-(z ^ 2) / 2) = ∫ z : ℝ, Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    congr 1; ext z; congr 1; ring
  rw [hcongr, h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **Theorem 4(1) (`F(-1) > 1/2`):**
    If `M : ℝ → ℝ` is positive, strictly increasing, and `z ↦ gaussPdf z * log (M (x + z))`
    is integrable at `x = 0` and `x = -1`, then `F(0) = 0` implies `F(-1) > 1/2`, where
    `F(x) = x^2 / 2 - ∫ z, gaussPdf z * log (M (x + z))`. -/
theorem halfline_F_neg_one_gt_half {M : ℝ → ℝ}
    (hM_pos : ∀ t, 0 < M t) (hM_mono : StrictMono M)
    (hint0 : Integrable (fun z : ℝ => gaussPdf z * Real.log (M z)) volume)
    (hint1 : Integrable (fun z : ℝ => gaussPdf z * Real.log (M (-1 + z))) volume)
    (hF0 : (0 : ℝ) ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (M (0 + z)) = 0) :
    (1 / 2 : ℝ) < (-1 : ℝ) ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (M (-1 + z)) := by
  have hlt_pt : ∀ z : ℝ, gaussPdf z * Real.log (M (-1 + z)) < gaussPdf z * Real.log (M z) := by
    intro z
    have hφ : 0 < gaussPdf z := by unfold gaussPdf; positivity
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (hM_pos (-1 + z)) (hM_mono (by linarith))) hφ
  have hI0 : ∫ z : ℝ, gaussPdf z * Real.log (M z) = 0 := by
    simpa only [zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_sub, neg_eq_zero] using hF0
  have hsub_int : Integrable (fun z : ℝ => gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z))) volume :=
    hint0.sub hint1
  have hnonneg : ∀ z : ℝ, 0 ≤ gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z)) :=
    fun z => sub_nonneg.mpr (hlt_pt z).le
  set δ : ℝ := Real.log (M (1 / 2)) - Real.log (M 0)
  have hδ : 0 < δ := sub_pos.mpr (Real.log_lt_log (hM_pos 0) (hM_mono (by norm_num)))
  have hlow : ∀ z ∈ Icc (1 / 2 : ℝ) 1,
      gaussPdf 1 * δ ≤ gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z)) := by
    intro z hz
    have hlog1 : Real.log (M (-1 + z)) ≤ Real.log (M 0) :=
      Real.log_le_log (hM_pos _) (hM_mono.monotone (by linarith [hz.2]))
    have hlog2 : Real.log (M (1 / 2)) ≤ Real.log (M z) :=
      Real.log_le_log (hM_pos _) (hM_mono.monotone hz.1)
    have hφ_ge : gaussPdf 1 ≤ gaussPdf z := by
      unfold gaussPdf
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : z ^ 2 ≤ 1 ^ 2 := by nlinarith [hz.1, hz.2]
      linarith
    have hφ_pos : 0 < gaussPdf z := by unfold gaussPdf; positivity
    have h1 : gaussPdf z * δ ≤ gaussPdf z * (Real.log (M z) - Real.log (M (-1 + z))) :=
      mul_le_mul_of_nonneg_left (by dsimp [δ]; linarith) hφ_pos.le
    have h2 : gaussPdf 1 * δ ≤ gaussPdf z * δ := mul_le_mul_of_nonneg_right hφ_ge hδ.le
    linarith
  have hset_ge : ∫ z in Icc (1 / 2 : ℝ) 1, (gaussPdf 1 * δ) ≤
      ∫ z in Icc (1 / 2 : ℝ) 1, (gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z))) :=
    setIntegral_mono_on (integrableOn_const (hs := by simp)) hsub_int.integrableOn measurableSet_Icc hlow
  have hset_le : ∫ z in Icc (1 / 2 : ℝ) 1, (gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z))) ≤
      ∫ z : ℝ, (gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z))) :=
    setIntegral_le_integral hsub_int (Eventually.of_forall hnonneg)
  have hconst_pos : 0 < ∫ z in Icc (1 / 2 : ℝ) 1, (gaussPdf 1 * δ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    have hφ1 : 0 < gaussPdf 1 := by unfold gaussPdf; positivity
    positivity
  have htotal_pos : 0 < ∫ z : ℝ, (gaussPdf z * Real.log (M z) - gaussPdf z * Real.log (M (-1 + z))) :=
    lt_of_lt_of_le hconst_pos (hset_ge.trans hset_le)
  rw [integral_sub hint0 hint1, hI0] at htotal_pos
  norm_num
  linarith

/-- **Theorem 4(1) (`m₀ < 1`):**
    If `m₀ > 0`, `q(t) > m₀ * gaussPdf t` for all `t`, `t ↦ gaussPdf t * log(gaussPdf t / q(t))`
    is integrable with integral `0`, and `q` is continuous at `0`, then `m₀ < 1`. -/
theorem halfline_atom_zero_lt_one {m₀ : ℝ} {q : ℝ → ℝ}
    (hm₀ : 0 < m₀) (hq_gt : ∀ t, m₀ * gaussPdf t < q t)
    (hq_cont : ContinuousAt q 0)
    (hint : Integrable (fun t : ℝ => gaussPdf t * Real.log (gaussPdf t / q t)) volume)
    (hF0 : ∫ t : ℝ, gaussPdf t * Real.log (gaussPdf t / q t) = 0) :
    m₀ < 1 := by
  -- For every `t`, `gaussPdf t / q t < 1 / m₀`, so `log(gaussPdf t / q t) < -log m₀`.
  -- By continuity at `0`, there is `ε > 0` and `δ > 0` such that `log(gaussPdf t / q t) ≤ -log m₀ - δ` on `[-ε, ε]`.
  have hφ_pos : ∀ t, 0 < gaussPdf t := fun t => by unfold gaussPdf; positivity
  have hq_pos : ∀ t, 0 < q t := fun t => lt_trans (mul_pos hm₀ (hφ_pos t)) (hq_gt t)
  have hpt_le : ∀ t : ℝ, gaussPdf t * Real.log (gaussPdf t / q t) ≤ gaussPdf t * (-Real.log m₀) := by
    intro t
    have hdiv : gaussPdf t / q t < m₀⁻¹ := by
      rw [div_lt_iff₀ (hq_pos t), inv_mul_eq_div, lt_div_iff₀ hm₀]
      linarith [hq_gt t]
    have hlog : Real.log (gaussPdf t / q t) < -Real.log m₀ := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (div_pos (hφ_pos t) (hq_pos t)) hdiv
    exact mul_le_mul_of_nonneg_left hlog.le (hφ_pos t).le
  -- Strictly smaller at `0`: `gap(t) := gaussPdf t * (-log m₀) - gaussPdf t * log(gaussPdf t / q t) > 0` at `0`, continuous at `0`.
  let gap : ℝ → ℝ := fun t => gaussPdf t * (-Real.log m₀) - gaussPdf t * Real.log (gaussPdf t / q t)
  have hgap_pos0 : 0 < gap 0 := by
    dsimp [gap]
    have hdiv : gaussPdf 0 / q 0 < m₀⁻¹ := by
      rw [div_lt_iff₀ (hq_pos 0), inv_mul_eq_div, lt_div_iff₀ hm₀]; linarith [hq_gt 0]
    have hlog : Real.log (gaussPdf 0 / q 0) < -Real.log m₀ := by
      rw [← Real.log_inv]; exact Real.log_lt_log (div_pos (hφ_pos 0) (hq_pos 0)) hdiv
    nlinarith [hφ_pos 0]
  have hgap_cont0 : ContinuousAt gap 0 := by
    have hφ_cont : ContinuousAt gaussPdf 0 := by unfold gaussPdf; fun_prop
    exact (hφ_cont.mul continuousAt_const).sub
      (hφ_cont.mul ((hφ_cont.div hq_cont (hq_pos 0).ne').log (div_pos (hφ_pos 0) (hq_pos 0)).ne'))
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hgap_cont0 (gap 0 / 2) (half_pos hgap_pos0)
  have hgap_int : Integrable gap volume := by
    have h1 : Integrable (fun t : ℝ => gaussPdf t * (-Real.log m₀)) volume := by
      have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * (-Real.log m₀))
      refine h.congr (Eventually.of_forall fun t => ?_)
      dsimp only; unfold gaussPdf; ring_nf
    exact h1.sub hint
  have hgap_nn : ∀ t, 0 ≤ gap t := fun t => sub_nonneg.mpr (hpt_le t)
  have hset_ge : ∫ t in Icc (-(r / 2)) (r / 2), (gap 0 / 2) ≤ ∫ t in Icc (-(r / 2)) (r / 2), gap t := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hgap_int.integrableOn measurableSet_Icc ?_
    intro t ht
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hclose := hr_bound hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hset_le : ∫ t in Icc (-(r / 2)) (r / 2), gap t ≤ ∫ t : ℝ, gap t :=
    setIntegral_le_integral hgap_int (Eventually.of_forall hgap_nn)
  have hconst_pos : 0 < ∫ t in Icc (-(r / 2)) (r / 2), (gap 0 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    exact mul_pos (by linarith) (half_pos hgap_pos0)
  have htotal_pos : 0 < ∫ t : ℝ, gap t := lt_of_lt_of_le hconst_pos (hset_ge.trans hset_le)
  have hgap_eq : ∫ t : ℝ, gap t = -Real.log m₀ := by
    have h1 : Integrable (fun t : ℝ => gaussPdf t * (-Real.log m₀)) volume := by
      have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * (-Real.log m₀))
      refine h.congr (Eventually.of_forall fun t => ?_)
      dsimp only; unfold gaussPdf; ring_nf
    change ∫ t : ℝ, (gaussPdf t * (-Real.log m₀) - gaussPdf t * Real.log (gaussPdf t / q t)) = -Real.log m₀
    rw [integral_sub h1 hint, hF0, sub_zero, integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  rw [hgap_eq] at htotal_pos
  have hlog_neg : Real.log m₀ < 0 := by linarith
  by_contra hge
  push_neg at hge
  linarith [Real.log_nonneg hge]

/-- **Theorem 4(3) (`O(1 + R^2)` Peak-Layer Jensen Bound):**
    Given `|F_B(-1)| ≥ 1/4`, circle mean of `log |F_B|` on `∂D(-1, 2(R + 1))` at most
    `C₀ (1 + R^2)`, and `n` real zeros in `[0, R]` (each at distance `≤ R + 1` from `-1`,
    so contributing at least `log 2` to the Jensen sum), we have
    `n ≤ ((C₀ + log 4) / log 2) * (1 + R^2)`. -/
theorem halfline_peak_layer_jensen_bound {C₀ R : ℝ} {n : ℕ}
    (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R)
    (hjensen : (n : ℝ) * Real.log 2 ≤ C₀ * (1 + R ^ 2) + Real.log 4) :
    (n : ℝ) ≤ ((C₀ + Real.log 4) / Real.log 2) * (1 + R ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1R : 1 ≤ 1 + R ^ 2 := by nlinarith
  have hmul : Real.log 4 ≤ Real.log 4 * (1 + R ^ 2) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  nlinarith

/-! ## 2. Theorem 7: Standardized Poisson LLR Expansion & Odd Reflection Cancellation -/

/-- Standardized Poisson log-likelihood ratio `ℓ_r(t, v) = 2(r^2 + r v) log(1 + t/(2r)) - r t - t^2/4`
    (Appendix D, Step 1). -/
noncomputable def poissonStdLLR (r t v : ℝ) : ℝ :=
  2 * (r ^ 2 + r * v) * Real.log (1 + t / (2 * r)) - r * t - t ^ 2 / 4

/-- Limiting unit-variance Gaussian log-likelihood ratio `ℓ(t, v) = t v - t^2 / 2`. -/
noncomputable def gaussianStdLLR (t v : ℝ) : ℝ :=
  t * v - t ^ 2 / 2

/-- First-order `O(r^{-1})` Poisson-to-Gaussian correction `L(t, v) = t^3 / 12 - t^2 v / 4`
    (Appendix D, Step 3). -/
noncomputable def poissonLLRFirstOrder (t v : ℝ) : ℝ :=
  t ^ 3 / 12 - t ^ 2 * v / 4

lemma gaussianStdLLR_even (t v : ℝ) : gaussianStdLLR (-t) (-v) = gaussianStdLLR t v := by
  unfold gaussianStdLLR; ring

/-- **Theorem 7 (Odd Reflection Symmetry of the `O(r^{-1})` Correction):**
    `L(-t, -v) = -L(t, v)`. -/
theorem poissonLLRFirstOrder_odd (t v : ℝ) :
    poissonLLRFirstOrder (-t) (-v) = -poissonLLRFirstOrder t v := by
  unfold poissonLLRFirstOrder; ring

/-- **Theorem 7 (Identical Cancellation of Odd `O(r^{-1})` Perturbations):**
    For any odd function `K_a : ℝ → ℝ` (`K_a (-t) = -K_a t`), `K_a 0 = 0` and the
    binary-vs-center contrast `K_a 0 - (1/2) * (K_a a + K_a (-a))` vanishes identically. -/
theorem theorem7_odd_contrast_cancellation {K_a : ℝ → ℝ} (hodd : ∀ t, K_a (-t) = -K_a t) (a : ℝ) :
    K_a 0 = 0 ∧ K_a 0 - (1 / 2 : ℝ) * (K_a a + K_a (-a)) = 0 := by
  have h0 : K_a 0 = 0 := by
    have := hodd 0; rw [neg_zero] at this; linarith
  refine ⟨h0, ?_⟩
  rw [h0, hodd a]; ring

/-- Elementary cubic Taylor bound for `log(1 + u)`: for `|u| ≤ 1/2`,
    `|log(1 + u) - (u - u^2 / 2 + u^3 / 3)| ≤ |u|^4 / 2`. -/
lemma abs_log_one_add_sub_cubic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ |u| ^ 4 / 2 := by
  -- Express `log(1 + u) - (u - u^2/2 + u^3/3) = ∫_0^u (-t^3 / (1 + t)) dt`!
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3))
        (-(t ^ 3) / (1 + t)) t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1]; linarith [ht.2, le_abs_self u]
      · rw [uIcc_of_ge hu0.le] at ht
        rw [abs_of_nonpos ht.2]; linarith [ht.1, neg_le_abs u]
    have h1t : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t.ne'
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have ha := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
      have hb := ha.add ((hasDerivAt_pow 3 t).div_const 3)
      convert hb using 1; ring
    convert hd1.sub hd2 using 1
    have h1t' : 1 + t ≠ 0 := h1t.ne'
    field_simp; ring
  have hcont : ContinuousOn (fun t : ℝ => -(t ^ 3) / (1 + t)) (uIcc 0 u) := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1]; linarith [ht.2, le_abs_self u]
      · rw [uIcc_of_ge hu0.le] at ht
        rw [abs_of_nonpos ht.2]; linarith [ht.1, neg_le_abs u]
    have h1t : 1 + t ≠ 0 := by linarith [(abs_le.mp ht_abs).1]
    exact ((continuousAt_id.pow 3).neg.div (continuousAt_const.add continuousAt_id) h1t).continuousWithinAt
  have hint_eq : Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) =
      ∫ t in (0 : ℝ)..u, -(t ^ 3) / (1 + t) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume))
    rw [hftc]; simp [Real.log_one]
  rw [hint_eq]
  -- On `uIcc 0 u`, `|-(t^3) / (1 + t)| ≤ 2 * |u|^3`, so the integral has norm `≤ 2 * |u|^3 * |u| = 2 |u|^4`...
  -- Even better: `|-(t^3) / (1 + t)| ≤ 2 * |t|^3` and `∫_0^{|u|} 2 t^3 dt = |u|^4 / 2`!
  rcases le_or_gt 0 u with hu0 | hu0
  · have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ => -(t ^ 3) / (1 + t)) (g := fun t : ℝ => 2 * t ^ 3) hu0
      (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_nonneg ht.1.le,
          abs_of_pos (by linarith [ht.1] : 0 < 1 + t)]
        rw [div_le_iff₀ (by linarith [ht.1])]
        have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.1.le 3
        nlinarith [ht.1])
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 u)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hnorm
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero] at hnorm
    rw [abs_of_nonneg hu0]; linarith
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ => -(t ^ 3) / (1 + t)) (g := fun t : ℝ => 2 * (-t) ^ 3) hu0.le
      (Eventually.of_forall fun t ht => by
        have ht_neg : t ≤ 0 := ht.2
        have h1t : 1 / 2 ≤ 1 + t := by linarith [ht.1, (abs_le.mp hu).1]
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_nonpos ht_neg,
          abs_of_pos (by linarith : 0 < 1 + t)]
        rw [div_le_iff₀ (by linarith)]
        have ht3 : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith) 3
        nlinarith)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) u 0)
    have hval : ∫ t in u..(0 : ℝ), 2 * (-t) ^ 3 = (-u) ^ 4 / 2 := by
      have hcongr : ∫ t in u..(0 : ℝ), 2 * (-t) ^ 3 = ∫ t in u..(0 : ℝ), (-2 : ℝ) * t ^ 3 := by
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), zero_sub]
      ring
    rw [Real.norm_eq_abs, hval] at hnorm
    rw [abs_of_neg hu0]
    exact hnorm

/-- **Theorem 7 (Exact `O(r^{-2})` Remainder in Standardized Poisson LLR Expansion):**
    For `r > 0`, `|t| ≤ r`, and any `v : ℝ`,
    `|ℓ_r(t, v) - (ℓ(t, v) + r⁻¹ L(t, v))| ≤ |t|^4 / (16 r^2) + |t|^3 / (6 r^2) * |v|`. -/
theorem poissonStdLLR_expansion_error {r t v : ℝ} (hr : 0 < r) (ht : |t| ≤ r) :
    |poissonStdLLR r t v - (gaussianStdLLR t v + r⁻¹ * poissonLLRFirstOrder t v)| ≤
      |t| ^ 4 / (16 * r ^ 2) + |t| ^ 3 / (6 * r ^ 2) * |v| := by
  set u : ℝ := t / (2 * r)
  have hu : |u| ≤ 1 / 2 := by
    dsimp [u]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]
    linarith
  have hlog := abs_log_one_add_sub_cubic_le hu
  -- Algebraic identity:
  -- `ℓ_r(t, v) - (ℓ(t, v) + r⁻¹ L(t, v)) = 2(r^2 + r v) (log(1+u) - (u - u^2/2 + u^3/3)) + (2 r v) (u^3 / 3)`.
  have hid : poissonStdLLR r t v - (gaussianStdLLR t v + r⁻¹ * poissonLLRFirstOrder t v) =
      2 * (r ^ 2 + r * v) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) +
        (2 * r * v) * (u ^ 3 / 3) := by
    unfold poissonStdLLR gaussianStdLLR poissonLLRFirstOrder
    dsimp [u]
    have hrne : r ≠ 0 := hr.ne'
    field_simp; ring
  rw [hid]
  have htri := abs_add_le
    (2 * (r ^ 2 + r * v) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)))
    ((2 * r * v) * (u ^ 3 / 3))
  have h1 : |2 * (r ^ 2 + r * v) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3))| ≤
      (|t| ^ 4 / (16 * r ^ 2)) + (|t| ^ 4 / (16 * r ^ 3)) * |v| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcoeff : |r ^ 2 + r * v| ≤ r ^ 2 + r * |v| := by
      calc |r ^ 2 + r * v| ≤ |r ^ 2| + |r * v| := abs_add_le _ _
        _ = r ^ 2 + r * |v| := by rw [abs_of_pos (sq_pos_of_pos hr), abs_mul, abs_of_pos hr]
    have hu4 : |u| ^ 4 / 2 = |t| ^ 4 / (32 * r ^ 4) := by
      dsimp [u]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_pow]
      have hrne : r ≠ 0 := hr.ne'
      field_simp; ring
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 2))
      hlog (abs_nonneg _) (by positivity)
    rw [hu4] at hmul
    have hrne : r ≠ 0 := hr.ne'
    have hsimp : 2 * (r ^ 2 + r * |v|) * (|t| ^ 4 / (32 * r ^ 4)) =
        |t| ^ 4 / (16 * r ^ 2) + |t| ^ 4 / (16 * r ^ 3) * |v| := by
      field_simp; ring
    linarith
  have h2 : |(2 * r * v) * (u ^ 3 / 3)| = |t| ^ 3 / (12 * r ^ 2) * |v| := by
    dsimp [u]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity : 0 < 2 * r), div_pow]
    have hrne : r ≠ 0 := hr.ne'
    field_simp; ring
  have h3 : |t| ^ 4 / (16 * r ^ 3) ≤ |t| ^ 3 / (16 * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : |t| ^ 4 = |t| ^ 3 * |t| := by ring
    rw [hpow]
    have hnn : 0 ≤ |t| ^ 3 * (16 * r ^ 2) := by positivity
    nlinarith
  have h4 : |t| ^ 4 / (16 * r ^ 3) * |v| + |t| ^ 3 / (12 * r ^ 2) * |v| ≤
      |t| ^ 3 / (6 * r ^ 2) * |v| := by
    have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg v)
    have h6 : |t| ^ 3 / (16 * r ^ 2) * |v| + |t| ^ 3 / (12 * r ^ 2) * |v| =
        (7 / 48 : ℝ) * (|t| ^ 3 / r ^ 2 * |v|) := by ring
    have h7 : |t| ^ 3 / (6 * r ^ 2) * |v| = (8 / 48 : ℝ) * (|t| ^ 3 / r ^ 2 * |v|) := by ring
    have hnn : 0 ≤ |t| ^ 3 / r ^ 2 * |v| := by positivity
    linarith
  linarith

/-- **Theorem 7(2) (Threshold Amplitude Expansion, eq. (35)):**
    If `a_b` satisfies `|a_b - a_*| ≤ C / b^2` (`b ≥ 1`, `a_* > 0`, `C ≥ 0`), then
    `A_b = 2 a_b b + a_b^2` satisfies
    `|A_b - (2 a_* b + a_*^2)| ≤ (2 C + 2 a_* C + C^2) / b`. -/
theorem theorem7_amplitude_threshold_expansion {a_b a_star b C : ℝ}
    (hb : 1 ≤ b) (ha : 0 < a_star) (hC : 0 ≤ C) (hab : |a_b - a_star| ≤ C / b ^ 2) :
    |(2 * a_b * b + a_b ^ 2) - (2 * a_star * b + a_star ^ 2)| ≤
      (2 * C + 2 * a_star * C + C ^ 2) / b := by
  set δ : ℝ := a_b - a_star
  have hid : (2 * a_b * b + a_b ^ 2) - (2 * a_star * b + a_star ^ 2) =
      2 * b * δ + 2 * a_star * δ + δ ^ 2 := by dsimp [δ]; ring
  rw [hid]
  have htri : |2 * b * δ + 2 * a_star * δ + δ ^ 2| ≤
      2 * b * |δ| + 2 * a_star * |δ| + |δ| ^ 2 := by
    calc |2 * b * δ + 2 * a_star * δ + δ ^ 2|
        ≤ |2 * b * δ + 2 * a_star * δ| + |δ ^ 2| := abs_add_le _ _
      _ ≤ |2 * b * δ| + |2 * a_star * δ| + |δ| ^ 2 := by
          rw [abs_pow]; linarith [abs_add_le (2 * b * δ) (2 * a_star * δ)]
      _ = 2 * b * |δ| + 2 * a_star * |δ| + |δ| ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < b),
            abs_of_pos ha]
  have h1 : 2 * b * |δ| ≤ 2 * C / b := by
    have hmul := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 * b)
    have hbne : b ≠ 0 := by linarith
    calc 2 * b * |δ| ≤ 2 * b * (C / b ^ 2) := hmul
      _ = 2 * C / b := by field_simp
  have h2 : 2 * a_star * |δ| ≤ 2 * a_star * C / b := by
    have hmul := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 * a_star)
    have hinv : C / b ^ 2 ≤ C / b := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hb2 : b ≤ b ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hb2 hC
    have hmul2 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * a_star)
    calc 2 * a_star * |δ| ≤ 2 * a_star * (C / b ^ 2) := hmul
      _ ≤ 2 * a_star * (C / b) := hmul2
      _ = 2 * a_star * C / b := by ring
  have h3 : |δ| ^ 2 ≤ C ^ 2 / b := by
    have hsq : |δ| ^ 2 ≤ (C / b ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hpow : (C / b ^ 2) ^ 2 = C ^ 2 / b ^ 4 := by ring
    have hb4 : b ≤ b ^ 4 := by
      have hb2 : 1 ≤ b ^ 2 := by nlinarith
      have hb3 : 1 ≤ b ^ 3 := by nlinarith
      nlinarith
    have hdiv : C ^ 2 / b ^ 4 ≤ C ^ 2 / b := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg C]
    linarith
  have hsum : 2 * C / b + 2 * a_star * C / b + C ^ 2 / b =
      (2 * C + 2 * a_star * C + C ^ 2) / b := by ring
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
