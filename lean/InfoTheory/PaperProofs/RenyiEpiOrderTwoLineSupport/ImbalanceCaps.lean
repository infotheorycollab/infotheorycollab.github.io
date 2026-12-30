import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Fourier

/-!
# Unit-Period Cosine Cap and Exact Fourier Coefficients (Appendix A, Steps 3–4)

For `0 < ζ < π`, defines the unit-period truncated cosine cap:
- `psi_unit ζ x = max 0 (cos (2π x) - cos ζ)` on `[-1/2, 1/2]`, `0` elsewhere
- `B_unit ζ = (sin ζ - ζ cos ζ) / π`
- `Q_unit ζ = (ζ / 2 - (3 / 2) sin ζ cos ζ + ζ cos² ζ) / π`
- `P_unit ζ x = psi_unit ζ x / B_unit ζ`
- `P1_unit ζ = cos ζ + Q_unit ζ / B_unit ζ`
- `P2_unit ζ = sin³ ζ / (3 π B_unit ζ)`

Proves:
1. `0 < B_unit ζ` and exact integrals `∫ psi_unit ζ = B_unit ζ`, `l2Sq (psi_unit ζ) = Q_unit ζ`.
2. `P_unit ζ` is an even `L²` probability density vanishing outside `(-1/2, 1/2)`.
3. Exact Fourier coefficients `cosCoeff 1 (P_unit ζ) 1 = P1_unit ζ` and
   `cosCoeff 1 (P_unit ζ) 2 = P2_unit ζ`.
4. Unit-period Parseval for any even zero-mean `h ∈ L¹ ∩ L²` vanishing outside `(-1/2, 1/2)`:
   `∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 = l2Sq h / 2`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set

noncomputable section

/-- Unit-period truncated cosine cap `ψ_ζ(x) = max 0 (cos(2πx) - cos ζ)` on `[-1/2, 1/2]`. -/
def psi_unit (ζ x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then max 0 (Real.cos (2 * Real.pi * x) - Real.cos ζ) else 0

/-- `B_ζ = (sin ζ - ζ cos ζ) / π`. -/
def B_unit (ζ : ℝ) : ℝ :=
  (Real.sin ζ - ζ * Real.cos ζ) / Real.pi

/-- `Q_ζ = (ζ / 2 - (3 / 2) sin ζ cos ζ + ζ cos² ζ) / π`. -/
def Q_unit (ζ : ℝ) : ℝ :=
  (ζ / 2 - (3 / 2) * Real.sin ζ * Real.cos ζ + ζ * Real.cos ζ ^ 2) / Real.pi

/-- Normalized unit-period cap density `P_ζ = ψ_ζ / B_ζ`. -/
def P_unit (ζ x : ℝ) : ℝ :=
  psi_unit ζ x / B_unit ζ

/-- First cosine coefficient of `P_ζ`: `P_1 = cos ζ + Q_ζ / B_ζ`. -/
def P1_unit (ζ : ℝ) : ℝ :=
  Real.cos ζ + Q_unit ζ / B_unit ζ

/-- Second cosine coefficient of `P_ζ`: `P_2 = sin³ ζ / (3 π B_ζ)`. -/
def P2_unit (ζ : ℝ) : ℝ :=
  Real.sin ζ ^ 3 / (3 * Real.pi * B_unit ζ)

/-- For `0 < ζ < π`, `0 < B_unit ζ`. -/
lemma B_unit_pos {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) : 0 < B_unit ζ := by
  unfold B_unit
  apply div_pos _ Real.pi_pos
  -- `g(t) = sin t - t cos t` has `g(0) = 0` and `g'(t) = t sin t > 0` on `(0, ζ)`.
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hg_cont : ContinuousOn g (Icc 0 ζ) := by
    exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
  have hg_deriv : ∀ t ∈ Ioo 0 ζ, HasDerivAt g (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have h3 := h1.sub h2
    convert h3 using 1; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => t * Real.sin t) hζ0 hg_cont hg_deriv
  have hc_pos : 0 < c * Real.sin c :=
    mul_pos hc.1 (Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans hζpi))
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hζ0.ne'] at hslope
  have : 0 < g ζ := by nlinarith
  exact this

/-- Support characterization of `psi_unit ζ`: for `0 < ζ < π`,
`psi_unit ζ x = if |x| ≤ ζ / (2π) then cos(2πx) - cos ζ else 0`. -/
lemma psi_unit_eq_if {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) (x : ℝ) :
    psi_unit ζ x = if |x| ≤ ζ / (2 * Real.pi) then Real.cos (2 * Real.pi * x) - Real.cos ζ else 0 := by
  have ha_lt : ζ / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold psi_unit
  by_cases hx1 : |x| ≤ 1 / 2
  · rw [if_pos hx1]
    have hcos_abs : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x|) := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [hcos_abs]
    have h2pix_nn : 0 ≤ 2 * Real.pi * |x| := by positivity
    have h2pix_le : 2 * Real.pi * |x| ≤ Real.pi := by nlinarith [Real.pi_pos]
    by_cases hx2 : |x| ≤ ζ / (2 * Real.pi)
    · rw [if_pos hx2]
      have hle : 2 * Real.pi * |x| ≤ ζ := (le_div_iff₀' (by positivity)).mp hx2
      have hcos_ge : Real.cos ζ ≤ Real.cos (2 * Real.pi * |x|) :=
        Real.strictAntiOn_cos.antitoneOn ⟨h2pix_nn, h2pix_le⟩ ⟨hζ0.le, hζpi.le⟩ hle
      rw [max_eq_right (by linarith), ← hcos_abs]
    · rw [if_neg hx2]
      push Not at hx2
      have hlt : ζ < 2 * Real.pi * |x| := (div_lt_iff₀' (by positivity)).mp hx2
      have hcos_lt : Real.cos (2 * Real.pi * |x|) < Real.cos ζ :=
        Real.strictAntiOn_cos ⟨hζ0.le, hζpi.le⟩ ⟨h2pix_nn, h2pix_le⟩ hlt
      exact max_eq_left (by linarith)
  · rw [if_neg hx1, if_neg (by linarith)]

lemma psi_unit_continuous {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    Continuous (psi_unit ζ) := by
  have ha_lt : ζ / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heq : psi_unit ζ = fun x =>
      if |x| ≤ ζ / (2 * Real.pi) then Real.cos (2 * Real.pi * x) - Real.cos ζ else 0 :=
    funext (psi_unit_eq_if hζ0 hζpi)
  rw [heq]
  -- Continuous piecewise function matching at `|x| = ζ / (2π)`
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hlt : |x| < ζ / (2 * Real.pi)
  · have hmem : {y : ℝ | |y| < ζ / (2 * Real.pi)} ∈ nhds x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hcont : ContinuousAt (fun y => Real.cos (2 * Real.pi * y) - Real.cos ζ) x :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousAt
    exact hcont.congr (Filter.eventually_of_mem hmem fun y hy => (if_pos (le_of_lt hy)).symm)
  · by_cases hgt : ζ / (2 * Real.pi) < |x|
    · have hmem : {y : ℝ | ζ / (2 * Real.pi) < |y|} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      exact continuousAt_const.congr (Filter.eventually_of_mem hmem fun y hy => (if_neg (not_le.mpr hy)).symm)
    · have heq_abs : |x| = ζ / (2 * Real.pi) := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hval : Real.cos (2 * Real.pi * x) - Real.cos ζ = 0 := by
        have hcos_abs : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x|) := by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, mul_neg, Real.cos_neg]
        rw [hcos_abs, heq_abs, mul_div_cancel₀ _ (by positivity), sub_self]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont : ContinuousAt (fun y => Real.cos (2 * Real.pi * y) - Real.cos ζ) x :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousAt
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h0 : (if |x| ≤ ζ / (2 * Real.pi) then Real.cos (2 * Real.pi * x) - Real.cos ζ else 0) = 0 := by
        rw [if_pos heq_abs.le, hval]
      rw [h0]
      by_cases hy' : |y| ≤ ζ / (2 * Real.pi)
      · rw [if_pos hy']; have := hδ_spec hy; rwa [hval] at this
      · rw [if_neg hy', dist_self]; exact hε

lemma psi_unit_supp {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    psi_unit ζ x = 0 := by
  rw [psi_unit_eq_if hζ0 hζpi]
  have ha_lt : ζ / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact if_neg (by linarith)

lemma psi_unit_nonneg (ζ x : ℝ) : 0 ≤ psi_unit ζ x := by
  unfold psi_unit; split_ifs; exact le_max_left _ _; exact le_rfl

lemma psi_unit_even (ζ : ℝ) : IsEvenFn (psi_unit ζ) := by
  intro x; unfold psi_unit
  rw [abs_neg, mul_neg, Real.cos_neg]

/-- Helper: rewrite `∫ x, (if |x| ≤ a then f x else 0)` as `∫ x in (-a)..a, f x`. -/
private lemma integral_if_abs_le {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, (if |x| ≤ a then f x else 0) = ∫ x in (-a)..a, f x := by
  have heq : (fun x => if |x| ≤ a then f x else 0) = (Icc (-a) a).indicator f := by
    ext x
    by_cases hx : x ∈ Icc (-a) a
    · rw [Set.indicator_of_mem hx, if_pos (abs_le.mpr hx)]
    · rw [Set.indicator_of_notMem hx, if_neg (fun h => hx (abs_le.mp h))]
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]

/-- Exact integral `∫ x, psi_unit ζ x = B_unit ζ` for `0 < ζ < π`. -/
lemma integral_psi_unit {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    ∫ x, psi_unit ζ x = B_unit ζ := by
  set a := ζ / (2 * Real.pi)
  have ha : 0 < a := by positivity
  simp_rw [psi_unit_eq_if hζ0 hζpi]
  rw [integral_if_abs_le (f := fun x => Real.cos (2 * Real.pi * x) - Real.cos ζ) ha.le (by fun_prop)]
  let F : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x) / (2 * Real.pi) - Real.cos ζ * x
  have hderiv : ∀ x ∈ uIcc (-a) a, HasDerivAt F (Real.cos (2 * Real.pi * x) - Real.cos ζ) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Real.sin (2 * Real.pi * t) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * x)) x := by
      have h0 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have hs := h0.sin.div_const (2 * Real.pi)
      convert hs using 1; field_simp [Real.pi_ne_zero]
    have h2 : HasDerivAt (fun t => Real.cos ζ * t) (Real.cos ζ) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.cos ζ)
    exact h1.sub h2
  have hint : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * x) - Real.cos ζ) volume (-a) a :=
    ((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pa : 2 * Real.pi * a = ζ := mul_div_cancel₀ _ (by positivity)
  have h2pna : 2 * Real.pi * (-a) = -ζ := by rw [mul_neg, h2pa]
  dsimp only [F]
  rw [h2pa, h2pna, Real.sin_neg]
  unfold B_unit
  have ha_eq : a = ζ / (2 * Real.pi) := rfl
  rw [ha_eq]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact `L²` squared norm `l2Sq (psi_unit ζ) = Q_unit ζ` for `0 < ζ < π`. -/
lemma l2Sq_psi_unit {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    l2Sq (psi_unit ζ) = Q_unit ζ := by
  set a := ζ / (2 * Real.pi)
  have ha : 0 < a := by positivity
  unfold l2Sq
  have hsq : (fun x => psi_unit ζ x ^ 2) =
      fun x => if |x| ≤ a then (Real.cos (2 * Real.pi * x) - Real.cos ζ) ^ 2 else 0 := by
    ext x; rw [psi_unit_eq_if hζ0 hζpi]; split_ifs <;> simp
  rw [hsq, integral_if_abs_le (f := fun x => (Real.cos (2 * Real.pi * x) - Real.cos ζ) ^ 2) ha.le (by fun_prop)]
  let F : ℝ → ℝ := fun x =>
    (1 / 2 + Real.cos ζ ^ 2) * x - (Real.cos ζ / Real.pi) * Real.sin (2 * Real.pi * x) +
    Real.sin (4 * Real.pi * x) / (8 * Real.pi)
  have hderiv : ∀ x ∈ uIcc (-a) a,
      HasDerivAt F ((Real.cos (2 * Real.pi * x) - Real.cos ζ) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => (1 / 2 + Real.cos ζ ^ 2) * t) (1 / 2 + Real.cos ζ ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 + Real.cos ζ ^ 2)
    have h2 : HasDerivAt (fun t => (Real.cos ζ / Real.pi) * Real.sin (2 * Real.pi * t))
        (2 * Real.cos ζ * Real.cos (2 * Real.pi * x)) x := by
      have h0 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have hs := h0.sin.const_mul (Real.cos ζ / Real.pi)
      convert hs using 1; field_simp [Real.pi_ne_zero]
    have h3 : HasDerivAt (fun t => Real.sin (4 * Real.pi * t) / (8 * Real.pi))
        (Real.cos (4 * Real.pi * x) / 2) x := by
      have h0 : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
      have hs := h0.sin.div_const (8 * Real.pi)
      convert hs using 1; field_simp [Real.pi_ne_zero]; ring
    have hall := (h1.sub h2).add h3
    convert hall using 1
    have hdouble : Real.cos (4 * Real.pi * x) = 2 * Real.cos (2 * Real.pi * x) ^ 2 - 1 := by
      have h4 : 4 * Real.pi * x = 2 * (2 * Real.pi * x) := by ring
      rw [h4, Real.cos_two_mul]
    rw [hdouble]; ring
  have hint : IntervalIntegrable (fun x => (Real.cos (2 * Real.pi * x) - Real.cos ζ) ^ 2) volume (-a) a :=
    (((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pa : 2 * Real.pi * a = ζ := mul_div_cancel₀ _ (by positivity)
  have h4pa : 4 * Real.pi * a = 2 * ζ := by
    calc 4 * Real.pi * a = 2 * (2 * Real.pi * a) := by ring
      _ = 2 * ζ := by rw [h2pa]
  dsimp only [F]
  simp only [mul_neg, h2pa, h4pa, Real.sin_neg, Real.sin_two_mul]
  unfold Q_unit
  have ha_eq : a = ζ / (2 * Real.pi) := rfl
  rw [ha_eq]
  field_simp [Real.pi_ne_zero]; ring

lemma psi_unit_hasFiniteL2 {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    HasFiniteL2 (psi_unit ζ) := by
  have hcont := psi_unit_continuous hζ0 hζpi
  have hsq_eq : (fun x => psi_unit ζ x ^ 2) = (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun x => psi_unit ζ x ^ 2) := by
    ext x
    by_cases hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
      have hgt : 1 / 2 ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h1 | h2
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
      rw [psi_unit_supp hζ0 hζpi hgt, zero_pow (by norm_num)]
  have hint : Integrable (fun x => psi_unit ζ x ^ 2) volume := by
    rw [hsq_eq]
    exact (hcont.pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hint

lemma P_unit_isDensity {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    IsDensity (P_unit ζ) := by
  have hB : 0 < B_unit ζ := B_unit_pos hζ0 hζpi
  have hcont := (psi_unit_continuous hζ0 hζpi).div_const (B_unit ζ)
  have heq_ind : P_unit ζ = (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (P_unit ζ) := by
    ext x
    by_cases hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
      have hgt : 1 / 2 ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h1 | h2
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
      unfold P_unit; rw [psi_unit_supp hζ0 hζpi hgt, zero_div]
  have hint : Integrable (P_unit ζ) volume := by
    rw [heq_ind]
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨hcont.aestronglyMeasurable, fun x => div_nonneg (psi_unit_nonneg ζ x) hB.le, hint, ?_⟩
  unfold P_unit
  rw [integral_div, integral_psi_unit hζ0 hζpi, div_self hB.ne']

lemma P_unit_hasFiniteL2 {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    HasFiniteL2 (P_unit ζ) := by
  have h : P_unit ζ = fun x => (B_unit ζ)⁻¹ * psi_unit ζ x := by
    ext x; unfold P_unit; ring
  rw [h]; exact hasFiniteL2_fun_const_mul _ (psi_unit_hasFiniteL2 hζ0 hζpi)

lemma P_unit_even (ζ : ℝ) : IsEvenFn (P_unit ζ) := fun x => by
  unfold P_unit; rw [psi_unit_even ζ x]

lemma P_unit_supp {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    P_unit ζ x = 0 := by
  unfold P_unit; rw [psi_unit_supp hζ0 hζpi hx, zero_div]

lemma l2Sq_P_unit {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    l2Sq (P_unit ζ) = Q_unit ζ / B_unit ζ ^ 2 := by
  unfold l2Sq P_unit
  have : (fun x => (psi_unit ζ x / B_unit ζ) ^ 2) = fun x => (B_unit ζ ^ 2)⁻¹ * psi_unit ζ x ^ 2 := by
    ext x; ring
  rw [this, integral_const_mul]
  change (B_unit ζ ^ 2)⁻¹ * l2Sq (psi_unit ζ) = Q_unit ζ / B_unit ζ ^ 2
  rw [l2Sq_psi_unit hζ0 hζpi, inv_mul_eq_div]

/-- Exact first cosine coefficient: `cosCoeff 1 (P_unit ζ) 1 = P1_unit ζ`. -/
lemma cosCoeff_P_unit_one {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    cosCoeff 1 (P_unit ζ) 1 = P1_unit ζ := by
  have hB : 0 < B_unit ζ := B_unit_pos hζ0 hζpi
  have hP := P_unit_isDensity hζ0 hζpi
  have hP2 := P_unit_hasFiniteL2 hζ0 hζpi
  unfold cosCoeff P1_unit
  have heq : (fun x => P_unit ζ x * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x / 1)) =
      fun x => Real.cos ζ * P_unit ζ x + (B_unit ζ)⁻¹ * psi_unit ζ x ^ 2 := by
    ext x
    have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) * x / 1 = 2 * Real.pi * x := by push_cast; ring
    rw [harg]
    rw [psi_unit_eq_if hζ0 hζpi x]
    unfold P_unit
    rw [psi_unit_eq_if hζ0 hζpi x]
    split_ifs
    · field_simp [hB.ne']; ring
    · simp
  rw [heq, integral_add (hP.2.2.1.const_mul _) ((psi_unit_hasFiniteL2 hζ0 hζpi).integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul, hP.2.2.2, mul_one]
  change Real.cos ζ + (B_unit ζ)⁻¹ * l2Sq (psi_unit ζ) = Real.cos ζ + Q_unit ζ / B_unit ζ
  rw [l2Sq_psi_unit hζ0 hζpi, inv_mul_eq_div]

/-- Exact second cosine coefficient: `cosCoeff 1 (P_unit ζ) 2 = P2_unit ζ`. -/
lemma cosCoeff_P_unit_two {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi) :
    cosCoeff 1 (P_unit ζ) 2 = P2_unit ζ := by
  have hB : 0 < B_unit ζ := B_unit_pos hζ0 hζpi
  set a := ζ / (2 * Real.pi)
  have ha : 0 < a := by positivity
  unfold cosCoeff P_unit
  have hrew : (fun x => psi_unit ζ x / B_unit ζ * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * x / 1)) =
      fun x => (B_unit ζ)⁻¹ * (if |x| ≤ a then (Real.cos (2 * Real.pi * x) - Real.cos ζ) * Real.cos (4 * Real.pi * x) else 0) := by
    ext x
    have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) * x / 1 = 4 * Real.pi * x := by push_cast; ring
    rw [harg, psi_unit_eq_if hζ0 hζpi x]
    split_ifs <;> ring
  rw [hrew, integral_const_mul,
      integral_if_abs_le (f := fun x => (Real.cos (2 * Real.pi * x) - Real.cos ζ) * Real.cos (4 * Real.pi * x)) ha.le (by fun_prop)]
  let F : ℝ → ℝ := fun x =>
    Real.sin (6 * Real.pi * x) / (12 * Real.pi) +
    Real.sin (2 * Real.pi * x) / (4 * Real.pi) -
    Real.cos ζ * Real.sin (4 * Real.pi * x) / (4 * Real.pi)
  have hderiv : ∀ x ∈ uIcc (-a) a,
      HasDerivAt F ((Real.cos (2 * Real.pi * x) - Real.cos ζ) * Real.cos (4 * Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Real.sin (6 * Real.pi * t) / (12 * Real.pi))
        (Real.cos (6 * Real.pi * x) / 2) x := by
      have h0 : HasDerivAt (fun t => 6 * Real.pi * t) (6 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (6 * Real.pi)
      convert h0.sin.div_const (12 * Real.pi) using 1; field_simp [Real.pi_ne_zero]; ring
    have h2 : HasDerivAt (fun t => Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * x) / 2) x := by
      have h0 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      convert h0.sin.div_const (4 * Real.pi) using 1; field_simp [Real.pi_ne_zero]; ring
    have h3 : HasDerivAt (fun t => Real.cos ζ * Real.sin (4 * Real.pi * t) / (4 * Real.pi))
        (Real.cos ζ * Real.cos (4 * Real.pi * x)) x := by
      have h0 : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
      convert (h0.sin.const_mul (Real.cos ζ)).div_const (4 * Real.pi) using 1
      field_simp [Real.pi_ne_zero]
    convert (h1.add h2).sub h3 using 1
    have hprod : Real.cos (2 * Real.pi * x) * Real.cos (4 * Real.pi * x) =
        (Real.cos (6 * Real.pi * x) + Real.cos (2 * Real.pi * x)) / 2 := by
      have hadd := Real.cos_add (4 * Real.pi * x) (2 * Real.pi * x)
      have hsub := Real.cos_sub (4 * Real.pi * x) (2 * Real.pi * x)
      have h6 : 4 * Real.pi * x + 2 * Real.pi * x = 6 * Real.pi * x := by ring
      have h2' : 4 * Real.pi * x - 2 * Real.pi * x = 2 * Real.pi * x := by ring
      rw [h6] at hadd; rw [h2'] at hsub
      linarith
    linarith
  have hint : IntervalIntegrable
      (fun x => (Real.cos (2 * Real.pi * x) - Real.cos ζ) * Real.cos (4 * Real.pi * x)) volume (-a) a :=
    (((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).mul
      (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pa : 2 * Real.pi * a = ζ := mul_div_cancel₀ _ (by positivity)
  have h4pa : 4 * Real.pi * a = 2 * ζ := by
    calc 4 * Real.pi * a = 2 * (2 * Real.pi * a) := by ring
      _ = 2 * ζ := by rw [h2pa]
  have h6pa : 6 * Real.pi * a = 3 * ζ := by
    calc 6 * Real.pi * a = 3 * (2 * Real.pi * a) := by ring
      _ = 3 * ζ := by rw [h2pa]
  dsimp only [F]
  rw [mul_neg, h6pa, mul_neg, h2pa, mul_neg, h4pa, Real.sin_neg, Real.sin_neg, Real.sin_neg]
  have hsin3 : Real.sin (3 * ζ) = 3 * Real.sin ζ - 4 * Real.sin ζ ^ 3 := Real.sin_three_mul ζ
  have hsin2 : Real.sin (2 * ζ) = 2 * Real.sin ζ * Real.cos ζ := Real.sin_two_mul ζ
  have hpyth : Real.cos ζ ^ 2 = 1 - Real.sin ζ ^ 2 := Real.cos_sq' ζ
  rw [hsin3, hsin2]
  unfold P2_unit
  field_simp [Real.pi_ne_zero, hB.ne']
  rw [hpyth]; ring

/-- Unit-period Parseval for an even zero-mean `h ∈ L¹ ∩ L²` vanishing outside `(-1/2, 1/2)`:
`∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 = l2Sq h / 2`. -/
theorem parseval_even_zero_mean_unit {h : ℝ → ℝ}
    (hh1 : Integrable h volume) (hh2 : HasFiniteL2 h) (hhe : IsEvenFn h)
    (hmean : ∫ x, h x = 0) (hsupp : ∀ x, 1 / 2 ≤ |x| → h x = 0) :
    Summable (fun k : ℕ => cosCoeff 1 h (k + 1) ^ 2) ∧
    ∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 = l2Sq h / 2 := by
  have hab : -(1 / 2 : ℝ) < -(1 / 2 : ℝ) + 1 := by norm_num
  have hL2_c : MemLp (fun x => (h x : ℂ)) 2 (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
    (Complex.ofRealCLM.comp_memLp' hh2).restrict _
  have hpars := hasSum_sq_fourierCoeffOn hab hL2_c
  have hsub : -(1 / 2 : ℝ) + 1 - -(1 / 2 : ℝ) = 1 := by ring
  have hRHS : (-(1 / 2 : ℝ) + 1 - -(1 / 2 : ℝ))⁻¹ •
      ∫ x in -(1 / 2 : ℝ)..(-(1 / 2 : ℝ) + 1), ‖(h x : ℂ)‖ ^ 2 = l2Sq h := by
    rw [hsub, inv_one, one_smul, intervalIntegral.integral_of_le hab.le,
        ← integral_indicator measurableSet_Ioc]
    unfold l2Sq; congr 1; ext x
    by_cases hx : x ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
    · rw [Set.indicator_of_mem hx]; simp [Complex.norm_real]
    · have h0 : h x = 0 := by
        apply hsupp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
        exact hx ⟨hlt.1, by linarith⟩
      rw [Set.indicator_of_notMem hx, h0]; simp
  rw [hRHS] at hpars
  have hcoeff : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (h x : ℂ)) n‖ ^ 2 =
      cosCoeff 1 h n.natAbs ^ 2 := by
    intro n
    have hfc : fourierCoeffOn hab (fun x => (h x : ℂ)) n = ((cosCoeff 1 h n.natAbs : ℝ) : ℂ) := by
      rw [fourierCoeffOn_eq_integral]
      have hint : ∫ x in -(1 / 2 : ℝ)..(-(1 / 2 : ℝ) + 1),
          fourier (T := -(1 / 2 : ℝ) + 1 - -(1 / 2 : ℝ)) (-n)
            (x : AddCircle (-(1 / 2 : ℝ) + 1 - -(1 / 2 : ℝ))) • (h x : ℂ) =
          ∫ x : ℝ, fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) • (h x : ℂ) := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
        congr 1; ext x
        by_cases hx : x ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
        · simp only [indicator_of_mem hx, smul_eq_mul, fourier_coe_apply, hsub]
        · have h0 : h x = 0 := by
            apply hsupp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
            exact hx ⟨hlt.1, by linarith⟩
          simp [hx, h0]
      rw [hint, hsub, integral_fourier_eq_cosCoeff hh1 hhe n]
      simp
    rw [hfc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hcoeff] at hpars
  have hsum_Z : Summable (fun n : ℤ => cosCoeff 1 h n.natAbs ^ 2) := hpars.summable
  have hsum_pos : Summable (fun k : ℕ => cosCoeff 1 h (k + 1) ^ 2) := by
    have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) := fun a b h => by
      have : a + 1 = b + 1 := Int.ofNat.inj h; omega
    simpa only [Function.comp_def, Int.natAbs_natCast] using hsum_Z.comp_injective hinj
  refine ⟨hsum_pos, ?_⟩
  have h0 : cosCoeff 1 h 0 = 0 := by unfold cosCoeff; simpa using hmean
  -- Split `∑' n : ℤ, f n.natAbs = f 0 + 2 * ∑' k : ℕ, f (k + 1)`
  have hsplit : ∑' n : ℤ, cosCoeff 1 h n.natAbs ^ 2 =
      cosCoeff 1 h 0 ^ 2 + 2 * ∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 := by
    have h1 : Summable (fun k : ℕ => cosCoeff 1 h (k : ℤ).natAbs ^ 2) :=
      hsum_Z.comp_injective Int.ofNat_injective
    have h2 : Summable (fun k : ℕ => cosCoeff 1 h (-(k + 1 : ℕ) : ℤ).natAbs ^ 2) :=
      hsum_Z.comp_injective (fun x y hxy => by
        have h' : ((x + 1 : ℕ) : ℤ) = ((y + 1 : ℕ) : ℤ) := neg_inj.mp hxy
        have h'' : x + 1 = y + 1 := Int.ofNat.inj h'
        omega)
    have hs := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => cosCoeff 1 h n.natAbs ^ 2) h1 h2
    have hnat : ∑' k : ℕ, cosCoeff 1 h (k : ℤ).natAbs ^ 2 =
        cosCoeff 1 h 0 ^ 2 + ∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 := by
      have hsn : Summable (fun k : ℕ => cosCoeff 1 h k ^ 2) := by simpa only [Int.natAbs_natCast] using h1
      simpa only [Int.natAbs_natCast] using hsn.tsum_eq_zero_add
    have hneg : ∑' k : ℕ, cosCoeff 1 h (-((k : ℤ) + 1)).natAbs ^ 2 =
        ∑' k : ℕ, cosCoeff 1 h (k + 1) ^ 2 := by
      refine tsum_congr fun k => ?_
      have : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
      rw [this]
    rw [hs, hnat, hneg]; ring
  rw [hpars.tsum_eq, h0, zero_pow (by norm_num), zero_add] at hsplit
  linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
