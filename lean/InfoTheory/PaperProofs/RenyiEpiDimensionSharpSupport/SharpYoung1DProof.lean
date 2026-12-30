import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung1D

/-!
# Completion of the 1D Sharp Young Convolution Inequality

Continuing from `SharpYoung1D.lean`, we prove:
1. Monotonicity `F'(t) ≥ 0` of the heat-flow trilinear functional `F(t)` on `(0, ∞)`.
2. Endpoint limit `lim_{t → 0⁺} F(t) = ∫∫ f(x) g(y) h(x + y) dx dy`.
3. Endpoint limit `lim_{t → ∞} F(t) = C_p C_q C_r ‖f‖_p ‖g‖_q ‖h‖_r`.
4. Extension from `C_c(ℝ)` to all nonnegative measurable functions `ℝ → ℝ≥0∞` via
   `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` and ordinary Young's inequality.
5. Dualized 1D convolution form `‖f * g‖_α ≤ (C_p C_q / C_α) ‖f‖_p ‖g‖_q`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-- The heat-flow trilinear functional written as a product integral on `ℝ × ℝ`. -/
noncomputable def heatTrilinearProd (φ₁ φ₂ φ₃ : ℝ → ℝ) (p q r a₁ a₂ a₃ t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, heatU φ₁ p a₁ t z.1 * heatU φ₂ q a₂ t z.2 * heatU φ₃ r a₃ t (z.1 + z.2)
    ∂(volume.prod volume)

/-- Helper: integrability of `z ↦ (1 + |z.1|^2)^2 * exp(-b1 * z.1^2) * ((1 + |z.2|^2)^2 * exp(-b2 * z.2^2))`. -/
lemma integrable_prod_poly4_gaussian {b1 b2 : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (C : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      C * ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
        ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2)))) (volume.prod volume) := by
  have hdom1 : Integrable (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) := by
    have h0 := integrable_pow_mul_exp_neg_mul_sq hb1 0
    have h2 := integrable_pow_mul_exp_neg_mul_sq hb1 2
    have h4 := integrable_pow_mul_exp_neg_mul_sq hb1 4
    have heq : (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) =
        fun x => (|x| ^ 0 * Real.exp (-b1 * x ^ 2)) +
          2 * (|x| ^ 2 * Real.exp (-b1 * x ^ 2)) + (|x| ^ 4 * Real.exp (-b1 * x ^ 2)) := by
      funext x; ring
    rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
  have hdom2 : Integrable (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) := by
    have h0 := integrable_pow_mul_exp_neg_mul_sq hb2 0
    have h2 := integrable_pow_mul_exp_neg_mul_sq hb2 2
    have h4 := integrable_pow_mul_exp_neg_mul_sq hb2 4
    have heq : (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) =
        fun y => (|y| ^ 0 * Real.exp (-b2 * y ^ 2)) +
          2 * (|y| ^ 2 * Real.exp (-b2 * y ^ 2)) + (|y| ^ 4 * Real.exp (-b2 * y ^ 2)) := by
      funext y; ring
    rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
  exact (hdom1.mul_prod hdom2).const_mul C

/-- Helper: `heatU` is continuous in `x` for `t > 0`. -/
lemma continuous_heatU_x (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun x => heatU Φ.φ p a t x) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatU_x Φ ha ht x).continuousAt

/-- Helper: `heatW` is continuous in `x` for `t > 0`. -/
lemma continuous_heatW_x (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun x => heatW Φ.φ p a t x) := by
  unfold heatW
  have hc_v : Continuous (heatFlow Φ.φ a t) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ ha ht x).continuousAt
  have hc_vx : Continuous (heatFlowDx Φ.φ a t) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlowDx_x Φ ha ht x).continuousAt
  have hne : ∀ x, heatFlow Φ.φ a t x ≠ 0 := fun x => (heatFlow_pos Φ ha ht x).ne'
  exact continuous_const.mul (hc_vx.div hc_v hne)

/-- Helper: `heatFlowDxx` is continuous in `x` for `t > 0`. -/
lemma continuous_heatFlowDxx_x (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun x => heatFlowDxx Φ.φ a t x) := by
  have hat : 0 < a * t := mul_pos ha ht
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_of_dominated
    (bound := fun w => (((|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) *
      (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2)) * Φ.φ w)
    (Eventually.of_forall fun y => by
      have hc : Continuous (fun w : ℝ =>
          ((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
            heatKernel (a * t) (y - w) * Φ.φ w) := by
        have hΦ := Φ.cont; unfold heatKernel; fun_prop
      exact hc.aestronglyMeasurable)
    ?_ (Φ.integrable.const_mul _)
    (Eventually.of_forall fun w => by
      have hc : Continuous (fun y : ℝ =>
          ((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
            heatKernel (a * t) (y - w) * Φ.φ w) := by
        unfold heatKernel; fun_prop
      exact hc.continuousAt)
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs]
  by_cases hw : |w| ≤ Φ.R
  · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w)]
    have hyx : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hyw : |y - w| ≤ |x| + 1 + Φ.R := by
      have h1 : |y - w| ≤ |y - x| + |x - w| := by simpa using abs_sub_le y x w
      have h2 : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
      linarith
    have hsq : (y - w) ^ 2 ≤ (|x| + 1 + Φ.R) ^ 2 := by
      rw [← sq_abs (y - w)]
      exact sq_le_sq' (by linarith [abs_nonneg (y - w), abs_nonneg x, Φ.hR]) hyw
    have h1 : |(y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))| ≤
        (|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
    have hG : heatKernel (a * t) (y - w) ≤ (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) := by
      unfold heatKernel
      have : Real.exp (-((y - w) ^ 2) / (4 * (a * t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * (a * t)) (-(1 : ℝ) / 2)]
    have hG0 := (heatKernel_pos hat (y - w)).le
    have hφ0 := Φ.nonneg w
    gcongr
  · push Not at hw; rw [Φ.supp w hw]; simp

/-- Helper: `heatUDt` is continuous in `x` for `t > 0`. -/
lemma continuous_heatUDt_x (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun x => heatUDt Φ.φ p a t x) := by
  unfold heatUDt
  have hc_v : Continuous (heatFlow Φ.φ a t) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ ha ht x).continuousAt
  have hc_vxx := continuous_heatFlowDxx_x Φ ha ht
  have hc_u := continuous_heatU_x Φ (p := p) ha ht
  have hne : ∀ x, heatFlow Φ.φ a t x ≠ 0 := fun x => (heatFlow_pos Φ ha ht x).ne'
  exact (continuous_const.mul (hc_vxx.div hc_v hne)).mul hc_u

/-- Helper: `heatUDxx` is continuous in `x` for `t > 0`. -/
lemma continuous_heatUDxx_x (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun x => heatUDxx Φ.φ p a t x) := by
  unfold heatUDxx
  have hc_v : Continuous (heatFlow Φ.φ a t) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ ha ht x).continuousAt
  have hc_vxx := continuous_heatFlowDxx_x Φ ha ht
  have hc_w := continuous_heatW_x Φ (p := p) ha ht
  have hc_u := continuous_heatU_x Φ (p := p) ha ht
  have hne : ∀ x, heatFlow Φ.φ a t x ≠ 0 := fun x => (heatFlow_pos Φ ha ht x).ne'
  exact ((continuous_const.mul (hc_vxx.div hc_v hne)).sub (continuous_const.mul (hc_w.pow 2))).mul hc_u

/-- Uniform polynomial-times-`heatU` bound for `heatUDt` when `u ∈ [t/2, 3t/2]`. -/
lemma heatUDt_bound_uniform (Φ : SmoothTestFn) {p a t u : ℝ} (hp : 0 < p) (ha : 0 < a)
    (ht : 0 < t) (hu : t / 2 ≤ u) (x : ℝ) :
    |heatUDt Φ.φ p a u x| ≤
      ((a / p) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2))))) *
      (1 + |x| ^ 2) * heatU Φ.φ p a u x := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hau : a * (t / 2) ≤ a * u := by nlinarith
  have hau0 : 0 < a * u := mul_pos ha hu0
  have hs0 : 0 < a * (t / 2) := by positivity
  unfold heatUDt
  rw [abs_mul, abs_mul, abs_of_pos (div_pos ha hp), abs_div,
    abs_of_pos (heatFlow_pos Φ ha hu0 x), abs_of_pos (heatU_pos Φ ha hu0 x)]
  refine mul_le_mul_of_nonneg_right ?_ (heatU_pos Φ ha hu0 x).le
  have hdxx := heatFlowDxx_bound Φ ha hu0 x
  have hdiv : |heatFlowDxx Φ.φ a u x| / heatFlow Φ.φ a u x ≤
      (|x| + Φ.R) ^ 2 / (4 * (a * u) ^ 2) + 1 / (2 * (a * u)) :=
    (div_le_iff₀ (heatFlow_pos Φ ha hu0 x)).mpr hdxx
  have hsq : (|x| + Φ.R) ^ 2 ≤ 2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
    have h1 : (|x| + Φ.R) ^ 2 ≤ 2 * (|x| ^ 2 + Φ.R ^ 2) := by nlinarith [sq_nonneg (|x| - Φ.R)]
    have h2 : |x| ^ 2 + Φ.R ^ 2 ≤ max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
      nlinarith [le_max_left (1 : ℝ) (Φ.R ^ 2), le_max_right (1 : ℝ) (Φ.R ^ 2), sq_nonneg |x|]
    linarith
  have hle1 : (|x| + Φ.R) ^ 2 / (4 * (a * u) ^ 2) + 1 / (2 * (a * u)) ≤
      ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2)))) * (1 + |x| ^ 2) := by
    have h1 : (|x| + Φ.R) ^ 2 / (4 * (a * u) ^ 2) ≤
        (2 * max 1 (Φ.R ^ 2)) / (4 * (a * (t / 2)) ^ 2) * (1 + |x| ^ 2) := by
      calc (|x| + Φ.R) ^ 2 / (4 * (a * u) ^ 2)
          ≤ (|x| + Φ.R) ^ 2 / (4 * (a * (t / 2)) ^ 2) := by gcongr
        _ ≤ (2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2)) / (4 * (a * (t / 2)) ^ 2) := by gcongr
        _ = (2 * max 1 (Φ.R ^ 2)) / (4 * (a * (t / 2)) ^ 2) * (1 + |x| ^ 2) := by ring
    have h2 : 1 / (2 * (a * u)) ≤ 1 / (2 * (a * (t / 2))) * (1 + |x| ^ 2) := by
      have h2a : 1 / (2 * (a * u)) ≤ 1 / (2 * (a * (t / 2))) := by gcongr
      nlinarith [div_pos one_pos (by positivity : 0 < 2 * (a * (t / 2))), sq_nonneg |x|]
    linarith
  calc a / p * (|heatFlowDxx Φ.φ a u x| / heatFlow Φ.φ a u x)
      ≤ a / p * (((2 * max 1 (Φ.R ^ 2)) / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2)))) * (1 + |x| ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdiv.trans hle1) (by positivity)
    _ = a / p * (2 * max 1 (Φ.R ^ 2) / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2)))) * (1 + |x| ^ 2) := by ring

/-- Uniform Gaussian upper bound on `heatU Φ.φ p a u x` for `u ∈ [t/2, 3t/2]`. -/
lemma heatU_le_gaussian_uniform (Φ : SmoothTestFn) {p a t u : ℝ} (hp : 0 < p) (ha : 0 < a)
    (ht : 0 < t) (hu1 : t / 2 ≤ u) (hu2 : u ≤ 3 * t / 2) (x : ℝ) :
    heatU Φ.φ p a u x ≤
      ((4 * Real.pi * (a * (t / 2))) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * (a * (t / 2)))) *
        (∫ w : ℝ, Φ.φ w)) ^ (1 / p) * Real.exp (-(1 / (12 * p * (a * t))) * x ^ 2) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have h1 := heatU_le_gaussian Φ hp ha hu0 x
  refine h1.trans ?_
  have hint0 := Φ.int_pos.le
  have hpow : (4 * Real.pi * (a * u)) ^ (-(1 : ℝ) / 2) ≤ (4 * Real.pi * (a * (t / 2))) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hexpR : Real.exp (Φ.R ^ 2 / (4 * (a * u))) ≤ Real.exp (Φ.R ^ 2 / (4 * (a * (t / 2)))) := by
    refine Real.exp_le_exp.mpr ?_
    gcongr
  have hexpx : Real.exp (-(x ^ 2) / (8 * p * (a * u))) ≤ Real.exp (-(1 / (12 * p * (a * t))) * x ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h12 : 8 * p * (a * u) ≤ 12 * p * (a * t) := by
      have h8 : 8 * u ≤ 12 * t := by linarith
      have hpa : 0 < p * a := mul_pos hp ha
      nlinarith
    have hdiv : x ^ 2 / (12 * p * (a * t)) ≤ x ^ 2 / (8 * p * (a * u)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) h12
    have hlhs : -(1 / (12 * p * (a * t))) * x ^ 2 = -(x ^ 2 / (12 * p * (a * t))) := by ring
    have hrhs : -(x ^ 2) / (8 * p * (a * u)) = -(x ^ 2 / (8 * p * (a * u))) := by ring
    linarith only [hdiv, hlhs, hrhs]
  gcongr

/-- Differentiation of `heatTrilinearProd` under the integral sign at `t > 0`. -/
lemma hasDerivAt_heatTrilinearProd (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r a₁ a₂ a₃ t : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ht : 0 < t) :
    HasDerivAt (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r a₁ a₂ a₃)
      (∫ z : ℝ × ℝ,
        (heatUDt Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2) +
         heatU Φ₁.φ p a₁ t z.1 * heatUDt Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2) +
         heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatUDt Φ₃.φ r a₃ t (z.1 + z.2))
        ∂(volume.prod volume)) t := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set b1 := 1 / (12 * p * (a₁ * t))
  set b2 := 1 / (12 * q * (a₂ * t))
  have hb1 : 0 < b1 := by positivity
  have hb2 : 0 < b2 := by positivity
  set K1 := ((4 * Real.pi * (a₁ * (t / 2))) ^ (-(1 : ℝ) / 2) *
      Real.exp (Φ₁.R ^ 2 / (4 * (a₁ * (t / 2)))) * (∫ w : ℝ, Φ₁.φ w)) ^ (1 / p)
  set K2 := ((4 * Real.pi * (a₂ * (t / 2))) ^ (-(1 : ℝ) / 2) *
      Real.exp (Φ₂.R ^ 2 / (4 * (a₂ * (t / 2)))) * (∫ w : ℝ, Φ₂.φ w)) ^ (1 / q)
  set K3 := Φ₃.M ^ (1 / r)
  have hK1p : 0 < K1 := Real.rpow_pos_of_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) Φ₁.int_pos) _
  have hK2p : 0 < K2 := Real.rpow_pos_of_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) Φ₂.int_pos) _
  have hK3p : 0 < K3 := Real.rpow_pos_of_pos Φ₃.hM _
  set D1 := (a₁ / p) * ((2 * max 1 (Φ₁.R ^ 2)) / (4 * (a₁ * (t / 2)) ^ 2) + 1 / (2 * (a₁ * (t / 2))))
  set D2 := (a₂ / q) * ((2 * max 1 (Φ₂.R ^ 2)) / (4 * (a₂ * (t / 2)) ^ 2) + 1 / (2 * (a₂ * (t / 2))))
  set D3 := (a₃ / r) * ((2 * max 1 (Φ₃.R ^ 2)) / (4 * (a₃ * (t / 2)) ^ 2) + 1 / (2 * (a₃ * (t / 2))))
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  have hD3 : 0 ≤ D3 := by positivity
  set Ctot := (D1 + D2 + 2 * D3) * K1 * K2 * K3
  set F' : ℝ → ℝ × ℝ → ℝ := fun u z =>
    heatUDt Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) +
    heatU Φ₁.φ p a₁ u z.1 * heatUDt Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) +
    heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatUDt Φ₃.φ r a₃ u (z.1 + z.2)
  unfold heatTrilinearProd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u (z : ℝ × ℝ) =>
      heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2))
    (F' := F')
    (bound := fun z : ℝ × ℝ =>
      Ctot * ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
        ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2))))
    (Metric.ball_mem_nhds t (by positivity : 0 < t / 2)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < t / 2)] with u hu
    have hu0 : 0 < u := by
      have : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      linarith [(abs_lt.mp this).1]
    have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ hu0
    have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ hu0
    have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ hu0
    exact (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
      (hc3.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
  · have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht
    have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht
    have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht
    have hm : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2))
        (volume.prod volume) :=
      (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
        (hc3.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
    refine (integrable_prod_poly4_gaussian hb1 hb2 (K1 * K2 * K3)).mono' hm
      (Eventually.of_forall fun z => ?_)
    have hu1 := heatU_pos Φ₁ (p := p) ha₁ ht z.1
    have hu2 := heatU_pos Φ₂ (p := q) ha₂ ht z.2
    have hu3 := heatU_pos Φ₃ (p := r) ha₃ ht (z.1 + z.2)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := heatU_le_gaussian_uniform Φ₁ hp0 ha₁ ht (u := t) (by linarith) (by linarith) z.1
    have h2 := heatU_le_gaussian_uniform Φ₂ hq0 ha₂ ht (u := t) (by linarith) (by linarith) z.2
    have h3 : heatU Φ₃.φ r a₃ t (z.1 + z.2) ≤ K3 :=
      Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht _).le (heatFlow_le_M Φ₃ ha₃ ht _) (by positivity)
    have hge1 : (1 : ℝ) ≤ (1 + |z.1| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.1|]
    have hge2 : (1 : ℝ) ≤ (1 + |z.2| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.2|]
    have hu10 := hu1.le; have hu20 := hu2.le; have hu30 := hu3.le
    calc heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2)
        ≤ (K1 * Real.exp (-b1 * z.1 ^ 2)) * (K2 * Real.exp (-b2 * z.2 ^ 2)) * K3 := by gcongr
      _ = K1 * K2 * K3 * (1 * Real.exp (-b1 * z.1 ^ 2) * (1 * Real.exp (-b2 * z.2 ^ 2))) := by ring
      _ ≤ K1 * K2 * K3 * ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
            ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2))) := by gcongr
  · have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht
    have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht
    have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht
    have hct1 := continuous_heatUDt_x Φ₁ (p := p) ha₁ ht
    have hct2 := continuous_heatUDt_x Φ₂ (p := q) ha₂ ht
    have hct3 := continuous_heatUDt_x Φ₃ (p := r) ha₃ ht
    have hcont : Continuous (F' t) :=
      ((((hct1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
          (hc3.comp (continuous_fst.add continuous_snd))).add
        (((hc1.comp continuous_fst).mul (hct2.comp continuous_snd)).mul
          (hc3.comp (continuous_fst.add continuous_snd)))).add
        (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
          (hct3.comp (continuous_fst.add continuous_snd)))
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun z u hu => ?_
    have habs : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu1 : t / 2 ≤ u := by linarith [(abs_lt.mp habs).1]
    have hu2 : u ≤ 3 * t / 2 := by linarith [(abs_lt.mp habs).2]
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
    rw [Real.norm_eq_abs]
    have hb1' := heatU_le_gaussian_uniform Φ₁ hp0 ha₁ ht hu1 hu2 z.1
    have hb2' := heatU_le_gaussian_uniform Φ₂ hq0 ha₂ ht hu1 hu2 z.2
    have hb3' : heatU Φ₃.φ r a₃ u (z.1 + z.2) ≤ K3 :=
      Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ hu0 _).le (heatFlow_le_M Φ₃ ha₃ hu0 _) (by positivity)
    have hdt1 := heatUDt_bound_uniform Φ₁ hp0 ha₁ ht hu1 z.1
    have hdt2 := heatUDt_bound_uniform Φ₂ hq0 ha₂ ht hu1 z.2
    have hdt3 := heatUDt_bound_uniform Φ₃ hr0 ha₃ ht hu1 (z.1 + z.2)
    have hp1 := (heatU_pos Φ₁ (p := p) ha₁ hu0 z.1).le
    have hp2 := (heatU_pos Φ₂ (p := q) ha₂ hu0 z.2).le
    have hp3 := (heatU_pos Φ₃ (p := r) ha₃ hu0 (z.1 + z.2)).le
    have hadd : 1 + |z.1 + z.2| ^ 2 ≤ 2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) := by
      have h1 : |z.1 + z.2| ^ 2 ≤ 2 * (|z.1| ^ 2 + |z.2| ^ 2) := by
        have htri := abs_add_le z.1 z.2
        have hsq := sq_le_sq' (by linarith only [abs_nonneg (z.1 + z.2), abs_nonneg z.1, abs_nonneg z.2, htri]) htri
        nlinarith only [sq_nonneg (|z.1| - |z.2|), hsq]
      nlinarith only [sq_nonneg |z.1|, sq_nonneg |z.2|, h1]
    have hsq1 : 1 + |z.1| ^ 2 ≤ (1 + |z.1| ^ 2) ^ 2 := by nlinarith only [sq_nonneg |z.1|]
    have hsq2 : 1 + |z.2| ^ 2 ≤ (1 + |z.2| ^ 2) ^ 2 := by nlinarith only [sq_nonneg |z.2|]
    have h1le1 : 1 ≤ (1 + |z.1| ^ 2) ^ 2 := by nlinarith only [sq_nonneg |z.1|]
    have h1le2 : 1 ≤ (1 + |z.2| ^ 2) ^ 2 := by nlinarith only [sq_nonneg |z.2|]
    set U := heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2)
    have hU_le : U ≤ K1 * K2 * K3 * (Real.exp (-b1 * z.1 ^ 2) * Real.exp (-b2 * z.2 ^ 2)) := by
      dsimp only [U]
      calc heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2)
          ≤ (K1 * Real.exp (-b1 * z.1 ^ 2)) * (K2 * Real.exp (-b2 * z.2 ^ 2)) * K3 := by gcongr
        _ = K1 * K2 * K3 * (Real.exp (-b1 * z.1 ^ 2) * Real.exp (-b2 * z.2 ^ 2)) := by ring
    have ht1 : |heatUDt Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2)| ≤
        D1 * (1 + |z.1| ^ 2) * U := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp2, abs_of_nonneg hp3]
      calc |heatUDt Φ₁.φ p a₁ u z.1| * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2)
          ≤ (D1 * (1 + |z.1| ^ 2) * heatU Φ₁.φ p a₁ u z.1) *
            heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) := by gcongr
        _ = D1 * (1 + |z.1| ^ 2) * U := by dsimp only [U]; ring
    have ht2 : |heatU Φ₁.φ p a₁ u z.1 * heatUDt Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2)| ≤
        D2 * (1 + |z.2| ^ 2) * U := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp3]
      calc heatU Φ₁.φ p a₁ u z.1 * |heatUDt Φ₂.φ q a₂ u z.2| * heatU Φ₃.φ r a₃ u (z.1 + z.2)
          ≤ heatU Φ₁.φ p a₁ u z.1 * (D2 * (1 + |z.2| ^ 2) * heatU Φ₂.φ q a₂ u z.2) *
            heatU Φ₃.φ r a₃ u (z.1 + z.2) := by gcongr
        _ = D2 * (1 + |z.2| ^ 2) * U := by dsimp only [U]; ring
    have ht3 : |heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatUDt Φ₃.φ r a₃ u (z.1 + z.2)| ≤
        2 * D3 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) * U := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
      calc heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * |heatUDt Φ₃.φ r a₃ u (z.1 + z.2)|
          ≤ heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 *
            (D3 * (1 + |z.1 + z.2| ^ 2) * heatU Φ₃.φ r a₃ u (z.1 + z.2)) := by gcongr
        _ ≤ heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 *
            (D3 * (2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2)) * heatU Φ₃.φ r a₃ u (z.1 + z.2)) := by gcongr
        _ = 2 * D3 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) * U := by dsimp only [U]; ring
    have hU0 : 0 ≤ U := by dsimp only [U]; positivity
    have htri : |F' u z| ≤
        (D1 * (1 + |z.1| ^ 2) + D2 * (1 + |z.2| ^ 2) + 2 * D3 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2)) * U := by
      dsimp only [F']
      have htr1 := abs_add_le
        (heatUDt Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) +
         heatU Φ₁.φ p a₁ u z.1 * heatUDt Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2))
        (heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatUDt Φ₃.φ r a₃ u (z.1 + z.2))
      have htr2 := abs_add_le
        (heatUDt Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2))
        (heatU Φ₁.φ p a₁ u z.1 * heatUDt Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2))
      linarith only [htr1, htr2, ht1, ht2, ht3]
    have hpoly : D1 * (1 + |z.1| ^ 2) + D2 * (1 + |z.2| ^ 2) + 2 * D3 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) ≤
        (D1 + D2 + 2 * D3) * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by
      have h1' : D1 * (1 + |z.1| ^ 2) ≤ D1 * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by
        calc D1 * (1 + |z.1| ^ 2) = D1 * (1 + |z.1| ^ 2) * 1 := by ring
          _ ≤ D1 * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by gcongr
      have h2' : D2 * (1 + |z.2| ^ 2) ≤ D2 * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by
        calc D2 * (1 + |z.2| ^ 2) = D2 * 1 * (1 + |z.2| ^ 2) := by ring
          _ ≤ D2 * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by gcongr
      have h3' : 2 * D3 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) ≤
          2 * D3 * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2 := by
        gcongr
      linarith only [h1', h2', h3']
    calc |F' u z|
        ≤ ((D1 + D2 + 2 * D3) * (1 + |z.1| ^ 2) ^ 2 * (1 + |z.2| ^ 2) ^ 2) *
          (K1 * K2 * K3 * (Real.exp (-b1 * z.1 ^ 2) * Real.exp (-b2 * z.2 ^ 2))) :=
          htri.trans (mul_le_mul hpoly hU_le hU0 (by positivity))
      _ = Ctot * ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
            ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2))) := by dsimp only [Ctot]; ring
  · exact integrable_prod_poly4_gaussian hb1 hb2 Ctot
  · refine Eventually.of_forall fun z u hu => ?_
    have hu0 : 0 < u := by
      have : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      linarith [(abs_lt.mp this).1]
    have hd1 := hasDerivAt_heatU_t Φ₁ (p := p) ha₁ hu0 z.1
    have hd2 := hasDerivAt_heatU_t Φ₂ (p := q) ha₂ hu0 z.2
    have hd3 := hasDerivAt_heatU_t Φ₃ (p := r) ha₃ hu0 (z.1 + z.2)
    have hprod := (hd1.mul hd2).mul hd3
    change HasDerivAt (fun s => heatU Φ₁.φ p a₁ s z.1 * heatU Φ₂.φ q a₂ s z.2 * heatU Φ₃.φ r a₃ s (z.1 + z.2)) _ u
    have hfn : (fun s => heatU Φ₁.φ p a₁ s z.1 * heatU Φ₂.φ q a₂ s z.2 * heatU Φ₃.φ r a₃ s (z.1 + z.2)) =
        ((fun s => heatU Φ₁.φ p a₁ s z.1) * (fun s => heatU Φ₂.φ q a₂ s z.2)) *
          (fun s => heatU Φ₃.φ r a₃ s (z.1 + z.2)) := rfl
    rw [hfn]
    convert hprod using 1
    dsimp only [F', Pi.mul_apply]; ring

set_option maxHeartbeats 800000 in
/-- **Heat-flow monotonicity (`F'(t) ≥ 0`):** For `1/p + 1/q + 1/r = 2`, `cᵢ = 1 - 1/pᵢ`,
`aᵢ = cᵢ / pᵢ`, the derivative of `heatTrilinearProd` at `t > 0` equals
`∫∫ (c₁ w₁ + c₂ w₂ - c₃ w₃)² u₁ u₂ u₃ ≥ 0`. -/
theorem hasDerivAt_heatTrilinearProd_nonneg (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2) {t : ℝ} (ht : 0 < t) :
    let c₁ := 1 - 1 / p
    let c₂ := 1 - 1 / q
    let c₃ := 1 - 1 / r
    let a₁ := c₁ / p
    let a₂ := c₂ / q
    let a₃ := c₃ / r
    ∃ d ≥ 0, HasDerivAt (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r a₁ a₂ a₃) d t := by
  intro c₁ c₂ c₃ a₁ a₂ a₃
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; rw [sub_pos, div_lt_one hp0]; exact hp
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; rw [sub_pos, div_lt_one hq0]; exact hq
  have hc₃ : 0 < c₃ := by dsimp only [c₃]; rw [sub_pos, div_lt_one hr0]; exact hr
  have ha₁ : 0 < a₁ := div_pos hc₁ hp0
  have ha₂ : 0 < a₂ := div_pos hc₂ hq0
  have ha₃ : 0 < a₃ := div_pos hc₃ hr0
  have hc_sum : c₁ + c₂ + c₃ = 1 := by dsimp only [c₁, c₂, c₃]; linarith
  have ha1_sq : a₁ * (p - 1) = c₁ ^ 2 := by dsimp only [a₁, c₁]; field_simp [hp0.ne']
  have ha2_sq : a₂ * (q - 1) = c₂ ^ 2 := by dsimp only [a₂, c₂]; field_simp [hq0.ne']
  have ha3_sq : a₃ * (r - 1) = c₃ ^ 2 := by dsimp only [a₃, c₃]; field_simp [hr0.ne']
  have ha_sum : a₁ + a₂ + a₃ = 2 * c₁ * c₂ + 2 * c₁ * c₃ + 2 * c₂ * c₃ := by
    have h1 : a₁ = c₁ - c₁ ^ 2 := by dsimp only [a₁, c₁]; field_simp [hp0.ne']; ring
    have h2 : a₂ = c₂ - c₂ ^ 2 := by dsimp only [a₂, c₂]; field_simp [hq0.ne']; ring
    have h3 : a₃ = c₃ - c₃ ^ 2 := by dsimp only [a₃, c₃]; field_simp [hr0.ne']; ring
    nlinarith
  set b1 := 1 / (12 * p * (a₁ * t))
  set b2 := 1 / (12 * q * (a₂ * t))
  have hb1 : 0 < b1 := by positivity
  have hb2 : 0 < b2 := by positivity
  set K1 := ((4 * Real.pi * (a₁ * (t / 2))) ^ (-(1 : ℝ) / 2) *
      Real.exp (Φ₁.R ^ 2 / (4 * (a₁ * (t / 2)))) * (∫ w : ℝ, Φ₁.φ w)) ^ (1 / p)
  set K2 := ((4 * Real.pi * (a₂ * (t / 2))) ^ (-(1 : ℝ) / 2) *
      Real.exp (Φ₂.R ^ 2 / (4 * (a₂ * (t / 2)))) * (∫ w : ℝ, Φ₂.φ w)) ^ (1 / q)
  set K3 := Φ₃.M ^ (1 / r)
  have hK1p : 0 < K1 := Real.rpow_pos_of_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) Φ₁.int_pos) _
  have hK2p : 0 < K2 := Real.rpow_pos_of_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) Φ₂.int_pos) _
  have hK3p : 0 < K3 := Real.rpow_pos_of_pos Φ₃.hM _
  set F' : ℝ → ℝ × ℝ → ℝ := fun u z =>
    heatUDt Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) +
    heatU Φ₁.φ p a₁ u z.1 * heatUDt Φ₂.φ q a₂ u z.2 * heatU Φ₃.φ r a₃ u (z.1 + z.2) +
    heatU Φ₁.φ p a₁ u z.1 * heatU Φ₂.φ q a₂ u z.2 * heatUDt Φ₃.φ r a₃ u (z.1 + z.2)
  have hderiv : HasDerivAt (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r a₁ a₂ a₃)
      (∫ z : ℝ × ℝ, F' t z ∂(volume.prod volume)) t :=
    hasDerivAt_heatTrilinearProd Φ₁ Φ₂ Φ₃ hp hq hr ha₁ ha₂ ha₃ ht
  -- Now prove `∫ F' t ≥ 0` using `heatUDt_eq` and `heat_ibp_identities`!
  refine ⟨∫ z : ℝ × ℝ, F' t z ∂(volume.prod volume), ?_, hderiv⟩
  set u₁ := heatU Φ₁.φ p a₁ t
  set u₂ := heatU Φ₂.φ q a₂ t
  set u₃ := heatU Φ₃.φ r a₃ t
  set w₁ := heatW Φ₁.φ p a₁ t
  set w₂ := heatW Φ₂.φ q a₂ t
  set w₃ := heatW Φ₃.φ r a₃ t
  set u₁' := heatUDx Φ₁.φ p a₁ t
  set u₂' := heatUDx Φ₂.φ q a₂ t
  set u₃' := heatUDx Φ₃.φ r a₃ t
  set u₁'' := heatUDxx Φ₁.φ p a₁ t
  set u₂'' := heatUDxx Φ₂.φ q a₂ t
  set u₃'' := heatUDxx Φ₃.φ r a₃ t
  -- Helper: integrability on ℝ × ℝ for any product `G1(x) G2(y) G3(x+y)` bounded by `D*(1+|.|^2)*ui`
  have hint_z : ∀ (G1 G2 G3 : ℝ → ℝ),
      Continuous G1 → Continuous G2 → Continuous G3 →
      (∃ M1 ≥ 0, ∀ x, |G1 x| ≤ M1 * (1 + |x| ^ 2) * u₁ x) →
      (∃ M2 ≥ 0, ∀ y, |G2 y| ≤ M2 * (1 + |y| ^ 2) * u₂ y) →
      (∃ M3 ≥ 0, ∀ z, |G3 z| ≤ M3 * (1 + |z| ^ 2) * u₃ z) →
      Integrable (fun z : ℝ × ℝ => G1 z.1 * G2 z.2 * G3 (z.1 + z.2)) (volume.prod volume) := by
    intro G1 G2 G3 hG1c hG2c hG3c ⟨M1, hM1, hG1⟩ ⟨M2, hM2, hG2⟩ ⟨M3, hM3, hG3⟩
    have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => G1 z.1 * G2 z.2 * G3 (z.1 + z.2))
        (volume.prod volume) :=
      (((hG1c.comp continuous_fst).mul (hG2c.comp continuous_snd)).mul
        (hG3c.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
    refine (integrable_prod_poly4_gaussian hb1 hb2 (2 * M1 * M2 * M3 * K1 * K2 * K3)).mono' hm
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hadd : 1 + |z.1 + z.2| ^ 2 ≤ 2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) := by
      have h1 : |z.1 + z.2| ^ 2 ≤ 2 * (|z.1| ^ 2 + |z.2| ^ 2) := by
        have htri := abs_add_le z.1 z.2
        have hsq := sq_le_sq' (by linarith [abs_nonneg (z.1 + z.2), abs_nonneg z.1, abs_nonneg z.2]) htri
        nlinarith [sq_nonneg (|z.1| - |z.2|)]
      nlinarith [sq_nonneg |z.1|, sq_nonneg |z.2|]
    have hb1' := heatU_le_gaussian_uniform Φ₁ hp0 ha₁ ht (u := t) (by linarith) (by linarith) z.1
    have hb2' := heatU_le_gaussian_uniform Φ₂ hq0 ha₂ ht (u := t) (by linarith) (by linarith) z.2
    have hb3' : u₃ (z.1 + z.2) ≤ K3 :=
      Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht _).le (heatFlow_le_M Φ₃ ha₃ ht _) (by positivity)
    have h10 := (heatU_pos Φ₁ (p := p) ha₁ ht z.1).le
    have h20 := (heatU_pos Φ₂ (p := q) ha₂ ht z.2).le
    have h30 := (heatU_pos Φ₃ (p := r) ha₃ ht (z.1 + z.2)).le
    calc |G1 z.1| * |G2 z.2| * |G3 (z.1 + z.2)|
        ≤ (M1 * (1 + |z.1| ^ 2) * (K1 * Real.exp (-b1 * z.1 ^ 2))) *
          (M2 * (1 + |z.2| ^ 2) * (K2 * Real.exp (-b2 * z.2 ^ 2))) *
          (M3 * (2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2)) * K3) := by
          gcongr
          · exact (hG1 z.1).trans (by gcongr)
          · exact (hG2 z.2).trans (by gcongr)
          · exact (hG3 (z.1 + z.2)).trans (by gcongr)
      _ = 2 * M1 * M2 * M3 * K1 * K2 * K3 *
          ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
            ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2))) := by ring
  -- Polynomial-Gaussian bounds for u_i, w_i * u_i, w_i^2 * u_i, u_i''
  have htr1 : ∃ M ≥ 0, ∀ x, |u₁ x| ≤ M * (1 + |x| ^ 2) * u₁ x :=
    ⟨1, zero_le_one, fun x => by rw [abs_of_pos (heatU_pos Φ₁ ha₁ ht x)]; nlinarith [heatU_pos Φ₁ (p := p) ha₁ ht x, sq_nonneg |x|]⟩
  have htr2 : ∃ M ≥ 0, ∀ y, |u₂ y| ≤ M * (1 + |y| ^ 2) * u₂ y :=
    ⟨1, zero_le_one, fun y => by rw [abs_of_pos (heatU_pos Φ₂ ha₂ ht y)]; nlinarith [heatU_pos Φ₂ (p := q) ha₂ ht y, sq_nonneg |y|]⟩
  have htr3 : ∃ M ≥ 0, ∀ z, |u₃ z| ≤ M * (1 + |z| ^ 2) * u₃ z :=
    ⟨1, zero_le_one, fun z => by rw [abs_of_pos (heatU_pos Φ₃ ha₃ ht z)]; nlinarith [heatU_pos Φ₃ (p := r) ha₃ ht z, sq_nonneg |z|]⟩
  have hbw : ∀ (Φ : SmoothTestFn) {s a : ℝ} (hs : 0 < s) (ha : 0 < a),
      ∃ M ≥ 0, ∀ x, |heatUDx Φ.φ s a t x| ≤ M * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
    intro Φ s a hs ha
    have hR0 := Φ.hR.le
    refine ⟨(1 + Φ.R) / (2 * s * (a * t)), by positivity, fun x => ?_⟩
    unfold heatUDx
    rw [abs_mul, abs_of_pos (heatU_pos Φ ha ht x)]
    refine mul_le_mul_of_nonneg_right ((heatW_bound Φ hs ha ht x).trans ?_) (heatU_pos Φ ha ht x).le
    have hlin : |x| + Φ.R ≤ (1 + Φ.R) * (1 + |x| ^ 2) := by nlinarith [sq_nonneg (|x| - 1), Φ.hR, abs_nonneg x]
    calc (|x| + Φ.R) / (2 * s * (a * t))
        ≤ ((1 + Φ.R) * (1 + |x| ^ 2)) / (2 * s * (a * t)) := div_le_div_of_nonneg_right hlin (by positivity)
      _ = (1 + Φ.R) / (2 * s * (a * t)) * (1 + |x| ^ 2) := by ring
  have hbw2 : ∀ (Φ : SmoothTestFn) {s a : ℝ} (hs : 0 < s) (ha : 0 < a),
      ∃ M ≥ 0, ∀ x, |(heatW Φ.φ s a t x) ^ 2 * heatU Φ.φ s a t x| ≤ M * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
    intro Φ s a hs ha
    refine ⟨(2 * max 1 (Φ.R ^ 2)) / (2 * s * (a * t)) ^ 2, by positivity, fun x => ?_⟩
    rw [abs_mul, abs_pow, abs_of_pos (heatU_pos Φ ha ht x)]
    refine mul_le_mul_of_nonneg_right ?_ (heatU_pos Φ ha ht x).le
    have hw := heatW_bound Φ hs ha ht x
    have hwsq : |heatW Φ.φ s a t x| ^ 2 ≤ ((|x| + Φ.R) / (2 * s * (a * t))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [div_pow] at hwsq
    have hsq : (|x| + Φ.R) ^ 2 ≤ 2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
      have h1 : (|x| + Φ.R) ^ 2 ≤ 2 * (|x| ^ 2 + Φ.R ^ 2) := by nlinarith [sq_nonneg (|x| - Φ.R)]
      have h2 : |x| ^ 2 + Φ.R ^ 2 ≤ max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
        nlinarith [le_max_left (1 : ℝ) (Φ.R ^ 2), le_max_right (1 : ℝ) (Φ.R ^ 2), sq_nonneg |x|]
      linarith
    calc |heatW Φ.φ s a t x| ^ 2
        ≤ (|x| + Φ.R) ^ 2 / (2 * s * (a * t)) ^ 2 := hwsq
      _ ≤ (2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2)) / (2 * s * (a * t)) ^ 2 := by gcongr
      _ = (2 * max 1 (Φ.R ^ 2)) / (2 * s * (a * t)) ^ 2 * (1 + |x| ^ 2) := by ring
  have hbdxx : ∀ (Φ : SmoothTestFn) {s a : ℝ} (hs : 1 < s) (ha : 0 < a),
      ∃ M ≥ 0, ∀ x, |heatUDxx Φ.φ s a t x| ≤ M * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
    intro Φ s a hs ha
    have hs0 : 0 < s := by linarith
    obtain ⟨Mw2, hMw2, hbw2'⟩ := hbw2 Φ hs0 ha
    refine ⟨(1 / s) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) + (s - 1) * Mw2,
      by positivity, fun x => ?_⟩
    -- Directly from `heatUDxx = (1/a) * heatUDt - (s-1) * w^2 * u`
    have hrel : heatUDxx Φ.φ s a t x = (1 / a) * heatUDt Φ.φ s a t x - (s - 1) * (heatW Φ.φ s a t x ^ 2 * heatU Φ.φ s a t x) := by
      have heq := heatUDt_eq Φ.φ s a t x
      field_simp [ha.ne']; linarith
    rw [hrel]
    have hdt_exact : |(1 / a) * heatUDt Φ.φ s a t x| ≤
        ((1 / s) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)))) * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
      unfold heatUDt
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos one_pos ha), abs_of_pos (div_pos ha hs0),
        abs_div, abs_of_pos (heatFlow_pos Φ ha ht x), abs_of_pos (heatU_pos Φ ha ht x)]
      have hdiv : |heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x ≤
          (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) :=
        (div_le_iff₀ (heatFlow_pos Φ ha ht x)).mpr (heatFlowDxx_bound Φ ha ht x)
      have hsq : (|x| + Φ.R) ^ 2 ≤ 2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
        have h1' : (|x| + Φ.R) ^ 2 ≤ 2 * (|x| ^ 2 + Φ.R ^ 2) := by nlinarith only [sq_nonneg (|x| - Φ.R)]
        have h2' : |x| ^ 2 + Φ.R ^ 2 ≤ max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
          nlinarith only [le_max_left (1 : ℝ) (Φ.R ^ 2), le_max_right (1 : ℝ) (Φ.R ^ 2), sq_nonneg |x|]
        linarith only [h1', h2']
      have hle1 : (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) ≤
          ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2) := by
        have h1' : (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) ≤
            (2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) * (1 + |x| ^ 2) := by
          rw [div_mul_eq_mul_div]; gcongr
        have h2' : 1 / (2 * (a * t)) ≤ 1 / (2 * (a * t)) * (1 + |x| ^ 2) := by
          nlinarith only [div_pos one_pos (by positivity : 0 < 2 * (a * t)), sq_nonneg |x|]
        linarith only [h1', h2']
      have hcancel : 1 / a * (a / s) = 1 / s := by field_simp [ha.ne', hs0.ne']
      have hu0 := (heatU_pos Φ (p := s) ha ht x).le
      calc 1 / a * (a / s * (|heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x) * heatU Φ.φ s a t x)
          = (1 / a * (a / s)) * (|heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x) * heatU Φ.φ s a t x := by ring
        _ = (1 / s) * (|heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x) * heatU Φ.φ s a t x := by rw [hcancel]
        _ ≤ (1 / s) * (((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2)) *
              heatU Φ.φ s a t x := by gcongr; exact hdiv.trans hle1
        _ = (1 / s) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2) *
              heatU Φ.φ s a t x := by ring
    have hw_term : |(s - 1) * (heatW Φ.φ s a t x ^ 2 * heatU Φ.φ s a t x)| ≤
        (s - 1) * Mw2 * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
      rw [abs_mul, abs_of_pos (by linarith only [hs] : 0 < s - 1)]
      have hm := mul_le_mul_of_nonneg_left (hbw2' x) (by linarith only [hs] : 0 ≤ s - 1)
      linarith only [hm]
    have htri := abs_sub ((1 / a) * heatUDt Φ.φ s a t x) ((s - 1) * (heatW Φ.φ s a t x ^ 2 * heatU Φ.φ s a t x))
    linarith only [htri, hdt_exact, hw_term]
  -- Now expand `∫ F' t` into the 6 integrable terms and apply `heat_ibp_identities`!
  have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht
  have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht
  have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht
  have hcw1 := continuous_heatW_x Φ₁ (p := p) ha₁ ht
  have hcw2 := continuous_heatW_x Φ₂ (p := q) ha₂ ht
  have hcw3 := continuous_heatW_x Φ₃ (p := r) ha₃ ht
  have hcdx1 : Continuous u₁' := hcw1.mul hc1
  have hcdx2 : Continuous u₂' := hcw2.mul hc2
  have hcdx3 : Continuous u₃' := hcw3.mul hc3
  have hcdxx1 := continuous_heatUDxx_x Φ₁ (p := p) ha₁ ht
  have hcdxx2 := continuous_heatUDxx_x Φ₂ (p := q) ha₂ ht
  have hcdxx3 := continuous_heatUDxx_x Φ₃ (p := r) ha₃ ht
  have hI_dxx1 := hint_z u₁'' u₂ u₃ hcdxx1 hc2 hc3 (hbdxx Φ₁ hp ha₁) htr2 htr3
  have hI_dxx2 := hint_z u₁ u₂'' u₃ hc1 hcdxx2 hc3 htr1 (hbdxx Φ₂ hq ha₂) htr3
  have hI_dxx3 := hint_z u₁ u₂ u₃'' hc1 hc2 hcdxx3 htr1 htr2 (hbdxx Φ₃ hr ha₃)
  have hI_w1 := hint_z (fun x => w₁ x ^ 2 * u₁ x) u₂ u₃ ((hcw1.pow 2).mul hc1) hc2 hc3 (hbw2 Φ₁ hp0 ha₁) htr2 htr3
  have hI_w2 := hint_z u₁ (fun y => w₂ y ^ 2 * u₂ y) u₃ hc1 ((hcw2.pow 2).mul hc2) hc3 htr1 (hbw2 Φ₂ hq0 ha₂) htr3
  have hI_w3 := hint_z u₁ u₂ (fun z => w₃ z ^ 2 * u₃ z) hc1 hc2 ((hcw3.pow 2).mul hc3) htr1 htr2 (hbw2 Φ₃ hr0 ha₃)
  have hI_12 := hint_z u₁' u₂' u₃ hcdx1 hcdx2 hc3 (hbw Φ₁ hp0 ha₁) (hbw Φ₂ hq0 ha₂) htr3
  have hI_13 := hint_z u₁' u₂ u₃' hcdx1 hc2 hcdx3 (hbw Φ₁ hp0 ha₁) htr2 (hbw Φ₃ hr0 ha₃)
  have hI_23 := hint_z u₁ u₂' u₃' hc1 hcdx2 hcdx3 htr1 (hbw Φ₂ hq0 ha₂) (hbw Φ₃ hr0 ha₃)
  have ⟨hibp1, hibp2, hibp3, hibp4, hibp5⟩ := heat_ibp_identities Φ₁ Φ₂ Φ₃ hp hq hr ha₁ ha₂ ha₃ ht
  -- Express `F' t z` using `heatUDt_eq`
  have hF'_eq : F' t = fun z : ℝ × ℝ =>
      a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
      a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2)) +
      a₃ * (u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2)) +
      c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2)) +
      c₂ ^ 2 * (u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2)) +
      c₃ ^ 2 * (u₁ z.1 * u₂ z.2 * (w₃ (z.1 + z.2) ^ 2 * u₃ (z.1 + z.2))) := by
    funext z
    dsimp only [F', u₁, u₂, u₃, u₁'', u₂'', u₃'', w₁, w₂, w₃]
    rw [heatUDt_eq Φ₁.φ p a₁ t z.1, heatUDt_eq Φ₂.φ q a₂ t z.2, heatUDt_eq Φ₃.φ r a₃ t (z.1 + z.2),
      ha1_sq, ha2_sq, ha3_sq]
    ring
  rw [hF'_eq]
  have h_int_sum :
      ∫ z : ℝ × ℝ, (a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
        a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2)) +
        a₃ * (u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2)) +
        c₂ ^ 2 * (u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2)) +
        c₃ ^ 2 * (u₁ z.1 * u₂ z.2 * (w₃ (z.1 + z.2) ^ 2 * u₃ (z.1 + z.2)))) ∂(volume.prod volume) =
      a₁ * (∫ z : ℝ × ℝ, u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      a₂ * (∫ z : ℝ × ℝ, u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      a₃ * (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume)) +
      c₁ ^ 2 * (∫ z : ℝ × ℝ, (w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      c₂ ^ 2 * (∫ z : ℝ × ℝ, u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      c₃ ^ 2 * (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * (w₃ (z.1 + z.2) ^ 2 * u₃ (z.1 + z.2)) ∂(volume.prod volume)) := by
    have ha1 := hI_dxx1.const_mul a₁
    have ha2 := hI_dxx2.const_mul a₂
    have ha3 := hI_dxx3.const_mul a₃
    have hw1 := hI_w1.const_mul (c₁ ^ 2)
    have hw2 := hI_w2.const_mul (c₂ ^ 2)
    have hw3 := hI_w3.const_mul (c₃ ^ 2)
    have h12 : Integrable (fun z : ℝ × ℝ => a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
        a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2))) (volume.prod volume) := ha1.add ha2
    have h123 : Integrable (fun z : ℝ × ℝ => a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
        a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2)) +
        a₃ * (u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2))) (volume.prod volume) := h12.add ha3
    have h1234 : Integrable (fun z : ℝ × ℝ => a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
        a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2)) +
        a₃ * (u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2))) (volume.prod volume) := h123.add hw1
    have h12345 : Integrable (fun z : ℝ × ℝ => a₁ * (u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2)) +
        a₂ * (u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2)) +
        a₃ * (u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2)) +
        c₂ ^ 2 * (u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2))) (volume.prod volume) := h1234.add hw2
    rw [integral_add h12345 hw3, integral_add h1234 hw2, integral_add h123 hw1,
      integral_add h12 ha3, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [h_int_sum]
  -- All three second-derivative integrals equal `I := ∫ u₁ u₂ u₃''`
  set I := ∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume)
  have hI1 : ∫ z : ℝ × ℝ, u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) = I := by
    rw [hibp1, ← hibp3]
  have hI2 : ∫ z : ℝ × ℝ, u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) = I := by
    rw [hibp2, ← hibp4]
  rw [hI1, hI2]
  have hcomb : a₁ * I + a₂ * I + a₃ * I =
      2 * c₁ * c₂ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) -
      2 * c₁ * c₃ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) -
      2 * c₂ * c₃ * (∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by
    have hI_eq1 : I = ∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) := hibp5
    have hI_eq2 : I = -(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := hibp3
    have hI_eq3 : I = -(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := hibp4
    calc a₁ * I + a₂ * I + a₃ * I
        = (a₁ + a₂ + a₃) * I := by ring
      _ = (2 * c₁ * c₂ + 2 * c₁ * c₃ + 2 * c₂ * c₃) * I := by rw [ha_sum]
      _ = 2 * c₁ * c₂ * I + 2 * c₁ * c₃ * I + 2 * c₂ * c₃ * I := by ring
      _ = 2 * c₁ * c₂ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
          2 * c₁ * c₃ * (-(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) +
          2 * c₂ * c₃ * (-(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) := by
          conv_lhs => arg 1; arg 1; rw [hI_eq1]
          conv_lhs => arg 1; arg 2; rw [hI_eq2]
          conv_lhs => arg 2; rw [hI_eq3]
      _ = 2 * c₁ * c₂ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) -
          2 * c₁ * c₃ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) -
          2 * c₂ * c₃ * (∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by ring
  -- Combine into `∫ (c₁ w₁ + c₂ w₂ - c₃ w₃)^2 * (u₁ u₂ u₃) ≥ 0`!
  have hsq_int :
      ∫ z : ℝ × ℝ, (c₁ * w₁ z.1 + c₂ * w₂ z.2 - c₃ * w₃ (z.1 + z.2)) ^ 2 *
        (u₁ z.1 * u₂ z.2 * u₃ (z.1 + z.2)) ∂(volume.prod volume) =
      2 * c₁ * c₂ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) -
      2 * c₁ * c₃ * (∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) -
      2 * c₂ * c₃ * (∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) +
      c₁ ^ 2 * (∫ z : ℝ × ℝ, (w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      c₂ ^ 2 * (∫ z : ℝ × ℝ, u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2) ∂(volume.prod volume)) +
      c₃ ^ 2 * (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * (w₃ (z.1 + z.2) ^ 2 * u₃ (z.1 + z.2)) ∂(volume.prod volume)) := by
    have hpt : (fun z : ℝ × ℝ => (c₁ * w₁ z.1 + c₂ * w₂ z.2 - c₃ * w₃ (z.1 + z.2)) ^ 2 *
        (u₁ z.1 * u₂ z.2 * u₃ (z.1 + z.2))) = fun z =>
        2 * c₁ * c₂ * (u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2)) +
        (-(2 * c₁ * c₃)) * (u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2)) +
        (-(2 * c₂ * c₃)) * (u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2)) +
        c₂ ^ 2 * (u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2)) +
        c₃ ^ 2 * (u₁ z.1 * u₂ z.2 * (w₃ (z.1 + z.2) ^ 2 * u₃ (z.1 + z.2))) := by
      funext z; dsimp only [u₁', u₂', u₃', heatUDx]; ring
    rw [hpt]
    have hm1 := hI_12.const_mul (2 * c₁ * c₂)
    have hm2 := hI_13.const_mul (-(2 * c₁ * c₃))
    have hm3 := hI_23.const_mul (-(2 * c₂ * c₃))
    have hw1 := hI_w1.const_mul (c₁ ^ 2)
    have hw2 := hI_w2.const_mul (c₂ ^ 2)
    have hw3 := hI_w3.const_mul (c₃ ^ 2)
    have h12 : Integrable (fun z : ℝ × ℝ => 2 * c₁ * c₂ * (u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2)) +
        (-(2 * c₁ * c₃)) * (u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2))) (volume.prod volume) := hm1.add hm2
    have h123 : Integrable (fun z : ℝ × ℝ => 2 * c₁ * c₂ * (u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2)) +
        (-(2 * c₁ * c₃)) * (u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2)) +
        (-(2 * c₂ * c₃)) * (u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2))) (volume.prod volume) := h12.add hm3
    have h1234 : Integrable (fun z : ℝ × ℝ => 2 * c₁ * c₂ * (u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2)) +
        (-(2 * c₁ * c₃)) * (u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2)) +
        (-(2 * c₂ * c₃)) * (u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2))) (volume.prod volume) := h123.add hw1
    have h12345 : Integrable (fun z : ℝ × ℝ => 2 * c₁ * c₂ * (u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2)) +
        (-(2 * c₁ * c₃)) * (u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2)) +
        (-(2 * c₂ * c₃)) * (u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2)) +
        c₁ ^ 2 * ((w₁ z.1 ^ 2 * u₁ z.1) * u₂ z.2 * u₃ (z.1 + z.2)) +
        c₂ ^ 2 * (u₁ z.1 * (w₂ z.2 ^ 2 * u₂ z.2) * u₃ (z.1 + z.2))) (volume.prod volume) := h1234.add hw2
    rw [integral_add h12345 hw3, integral_add h1234 hw2, integral_add h123 hw1,
      integral_add h12 hm3, integral_add hm1 hm2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hnonneg : 0 ≤ ∫ z : ℝ × ℝ, (c₁ * w₁ z.1 + c₂ * w₂ z.2 - c₃ * w₃ (z.1 + z.2)) ^ 2 *
      (u₁ z.1 * u₂ z.2 * u₃ (z.1 + z.2)) ∂(volume.prod volume) :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (heatU_pos Φ₁ ha₁ ht z.1).le (heatU_pos Φ₂ ha₂ ht z.2).le)
        (heatU_pos Φ₃ ha₃ ht (z.1 + z.2)).le)
  linarith

/-- Monotonicity of `heatTrilinearProd` on `(0, ∞)`. -/
theorem monotoneOn_heatTrilinearProd (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2) :
    let c₁ := 1 - 1 / p
    let c₂ := 1 - 1 / q
    let c₃ := 1 - 1 / r
    MonotoneOn (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r (c₁ / p) (c₂ / q) (c₃ / r)) (Ioi 0) := by
  intro c₁ c₂ c₃
  have hdiff : ∀ t ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r (c₁ / p) (c₂ / q) (c₃ / r)) t ∧
      0 ≤ deriv (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r (c₁ / p) (c₂ / q) (c₃ / r)) t := by
    intro t ht
    obtain ⟨d, hd0, hdt⟩ := hasDerivAt_heatTrilinearProd_nonneg Φ₁ Φ₂ Φ₃ hp hq hr hsum ht
    exact ⟨hdt.differentiableAt, by rw [hdt.deriv]; exact hd0⟩
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hdiff t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hdiff t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hdiff t (interior_subset ht)).2)

/-! ### Part 4: Endpoint `t → 0⁺` -/

/-- Second moment of the 1D heat kernel: `∫ u² G_s(u) du = 2 s`. -/
lemma integral_sq_mul_heatKernel {s : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, u ^ 2 * heatKernel s u = 2 * s := by
  have hint0 : Integrable (fun u : ℝ => heatKernel s u) := by
    unfold heatKernel
    have h2 : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * s))) =
        fun u => Real.exp (-(1 / (4 * s)) * u ^ 2) := by funext u; congr 1; ring
    have h3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * s))) := by
      rw [h2]; exact integrable_exp_neg_mul_sq (by positivity)
    exact h3.const_mul _
  have hint1 : Integrable (fun u : ℝ => u * heatKernel s u) := by
    refine ((integrable_pow_mul_exp_neg_mul_sq (b := 1 / (4 * s)) (by positivity) 1).const_mul
      ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2))).mono' (by unfold heatKernel; fun_prop)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hs u)]
    unfold heatKernel
    have hexp : Real.exp (-(u ^ 2) / (4 * s)) = Real.exp (-(1 / (4 * s)) * u ^ 2) := by congr 1; ring
    rw [hexp, pow_one]; ring_nf; exact le_rfl
  have hint2 : Integrable (fun u : ℝ => u * (-(u / (2 * s)) * heatKernel s u)) := by
    refine ((integrable_pow_mul_exp_neg_mul_sq (b := 1 / (4 * s)) (by positivity) 2).const_mul
      ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2) / (2 * s))).mono' (by unfold heatKernel; fun_prop)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s),
      abs_of_pos (heatKernel_pos hs u)]
    unfold heatKernel
    have hexp : Real.exp (-(u ^ 2) / (4 * s)) = Real.exp (-(1 / (4 * s)) * u ^ 2) := by congr 1; ring
    rw [hexp]; ring_nf; exact le_rfl
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun u : ℝ => u) (u' := fun _ => (1 : ℝ))
    (v := heatKernel s) (v' := fun u => -(u / (2 * s)) * heatKernel s u)
    (fun u _ => hasDerivAt_id' u)
    (fun u _ => hasDerivAt_heatKernel_x hs u)
    (by change Integrable (fun u : ℝ => u * (-(u / (2 * s)) * heatKernel s u)); exact hint2)
    (by change Integrable (fun u : ℝ => (1 : ℝ) * heatKernel s u); simpa using hint0)
    (by change Integrable (fun u : ℝ => u * heatKernel s u); exact hint1)
  have hlhs : (fun u : ℝ => u * (-(u / (2 * s)) * heatKernel s u)) =
      fun u => (-(1 / (2 * s))) * (u ^ 2 * heatKernel s u) := by funext u; ring
  rw [hlhs, integral_const_mul] at hibp
  have hrhs : ∫ u : ℝ, (1 : ℝ) * heatKernel s u = 1 := by simpa using integral_heatKernel hs
  rw [hrhs] at hibp
  have hmul := congrArg (fun z => -(2 * s) * z) hibp
  have hcancel : -(2 * s) * (-(1 / (2 * s))) = 1 := by field_simp [hs.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

/-- Pointwise convergence `heatFlow Φ.φ a t x → Φ.φ x` as `t → 0⁺`. -/
lemma tendsto_heatFlow_zero (Φ : SmoothTestFn) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Tendsto (fun t => heatFlow Φ.φ a t x) (𝓝[>] 0) (𝓝 (Φ.φ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp Φ.cont.continuousAt (ε / 2) (by linarith)
  have hmem : Ioo (0 : ℝ) (ε * δ ^ 2 / (8 * Φ.M * a)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by have := Φ.hM; positivity)
  filter_upwards [hmem] with t ht
  have hat : 0 < a * t := mul_pos ha ht.1
  rw [Real.dist_eq]
  -- Write `heatFlow - Φ.φ x = ∫ u, heatKernel (a*t) u * (Φ.φ (x - u) - Φ.φ x)`
  have hsub : heatFlow Φ.φ a t x - Φ.φ x =
      ∫ u : ℝ, heatKernel (a * t) u * (Φ.φ (x - u) - Φ.φ x) := by
    have htr : heatFlow Φ.φ a t x = ∫ u : ℝ, heatKernel (a * t) u * Φ.φ (x - u) := by
      unfold heatFlow
      have h1 := integral_sub_left_eq_self (fun u => heatKernel (a * t) u * Φ.φ (x - u)) volume x
      simp_rw [sub_sub_cancel] at h1
      exact h1
    have hconst : Φ.φ x = ∫ u : ℝ, heatKernel (a * t) u * Φ.φ x := by
      rw [integral_mul_const, integral_heatKernel hat, one_mul]
    have hintG : Integrable (fun u : ℝ => heatKernel (a * t) u) := by
      unfold heatKernel
      have h2 : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) =
          fun u => Real.exp (-(1 / (4 * (a * t))) * u ^ 2) := by funext u; congr 1; ring
      have h3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) := by
        rw [h2]; exact integrable_exp_neg_mul_sq (by positivity)
      exact h3.const_mul _
    have hint1 : Integrable (fun u : ℝ => heatKernel (a * t) u * Φ.φ (x - u)) := by
      have hcs : HasCompactSupport (fun u : ℝ => heatKernel (a * t) u * Φ.φ (x - u)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x - Φ.R) (b := x + Φ.R)) ?_
        intro u hu
        rw [Function.mem_support] at hu
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        have hgt : Φ.R < |x - u| := by
          rcases hnot with h1 | h2
          · rw [abs_of_pos (by linarith [Φ.hR])]; linarith
          · rw [abs_of_neg (by linarith [Φ.hR])]; linarith
        exact hu (by rw [Φ.supp (x - u) hgt, mul_zero])
      have hcont : Continuous (fun u : ℝ => heatKernel (a * t) u * Φ.φ (x - u)) := by
        have hΦ := Φ.cont; unfold heatKernel; fun_prop
      exact hcont.integrable_of_hasCompactSupport hcs
    conv_lhs => rw [htr, hconst]
    rw [← integral_sub hint1 (hintG.mul_const (Φ.φ x))]
    congr 1; funext u; ring
  rw [hsub]
  -- Pointwise bound: `|G(u) * (φ(x - u) - φ(x))| ≤ (ε/2) * G(u) + (2 M / δ^2) * u^2 * G(u)`!
  have hpt : ∀ u : ℝ, |heatKernel (a * t) u * (Φ.φ (x - u) - Φ.φ x)| ≤
      (ε / 2) * heatKernel (a * t) u + (2 * Φ.M / δ ^ 2) * (u ^ 2 * heatKernel (a * t) u) := fun u => by
    rw [abs_mul, abs_of_pos (heatKernel_pos hat u)]
    by_cases hu : |u| < δ
    · have hdist : |Φ.φ (x - u) - Φ.φ x| < ε / 2 := by
        have h1 : dist (x - u) x < δ := by simpa [Real.dist_eq] using hu
        simpa [Real.dist_eq] using hcont h1
      have hG := (heatKernel_pos hat u).le
      have h2 : 0 ≤ (2 * Φ.M / δ ^ 2) * (u ^ 2 * heatKernel (a * t) u) := by
        have := Φ.hM.le; positivity
      nlinarith
    · push Not at hu
      have hdiff : |Φ.φ (x - u) - Φ.φ x| ≤ 2 * Φ.M := by
        have h1 := Φ.nonneg (x - u); have h2 := Φ.bound (x - u)
        have h3 := Φ.nonneg x; have h4 := Φ.bound x
        rw [abs_le]; constructor <;> linarith
      have hsq : 1 ≤ u ^ 2 / δ ^ 2 := by
        rw [one_le_div (by positivity)]
        rw [← sq_abs u]
        exact sq_le_sq' (by linarith [abs_nonneg u, hδ]) hu
      have hG := (heatKernel_pos hat u).le
      have hM0 := Φ.hM.le
      have h1 : heatKernel (a * t) u * |Φ.φ (x - u) - Φ.φ x| ≤
          (2 * Φ.M / δ ^ 2) * (u ^ 2 * heatKernel (a * t) u) := by
        calc heatKernel (a * t) u * |Φ.φ (x - u) - Φ.φ x|
            ≤ heatKernel (a * t) u * (2 * Φ.M) := mul_le_mul_of_nonneg_left hdiff hG
          _ = 2 * Φ.M * heatKernel (a * t) u * 1 := by ring
          _ ≤ 2 * Φ.M * heatKernel (a * t) u * (u ^ 2 / δ ^ 2) := by gcongr
          _ = (2 * Φ.M / δ ^ 2) * (u ^ 2 * heatKernel (a * t) u) := by ring
      have h2 : 0 ≤ (ε / 2) * heatKernel (a * t) u := by positivity
      linarith
  have hintG : Integrable (fun u : ℝ => heatKernel (a * t) u) := by
    unfold heatKernel
    have h2 : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) =
        fun u => Real.exp (-(1 / (4 * (a * t))) * u ^ 2) := by funext u; congr 1; ring
    have h3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) := by
      rw [h2]; exact integrable_exp_neg_mul_sq (by positivity)
    exact h3.const_mul _
  have hintSqG : Integrable (fun u : ℝ => u ^ 2 * heatKernel (a * t) u) := by
    refine ((integrable_pow_mul_exp_neg_mul_sq (b := 1 / (4 * (a * t))) (by positivity) 2).const_mul
      ((4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2))).mono' (by unfold heatKernel; fun_prop)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (heatKernel_pos hat u)]
    unfold heatKernel
    have hexp : Real.exp (-(u ^ 2) / (4 * (a * t))) = Real.exp (-(1 / (4 * (a * t))) * u ^ 2) := by congr 1; ring
    rw [hexp, sq_abs]; ring_nf; exact le_rfl
  have hint_rhs : Integrable (fun u : ℝ => (ε / 2) * heatKernel (a * t) u +
      (2 * Φ.M / δ ^ 2) * (u ^ 2 * heatKernel (a * t) u)) :=
    (hintG.const_mul (ε / 2)).add (hintSqG.const_mul (2 * Φ.M / δ ^ 2))
  have hint_lhs : Integrable (fun u : ℝ => |heatKernel (a * t) u * (Φ.φ (x - u) - Φ.φ x)|) := by
    refine hint_rhs.mono' ?_ (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt u)
    have hΦ := Φ.cont; unfold heatKernel; fun_prop
  have hmono := (abs_integral_le_integral_abs).trans (integral_mono hint_lhs hint_rhs hpt)
  rw [integral_add (hintG.const_mul _) (hintSqG.const_mul _),
    integral_const_mul, integral_const_mul, integral_heatKernel hat,
    integral_sq_mul_heatKernel hat, mul_one] at hmono
  have hsmall : (2 * Φ.M / δ ^ 2) * (2 * (a * t)) < ε / 2 := by
    have h1 : t < ε * δ ^ 2 / (8 * Φ.M * a) := ht.2
    have hM := Φ.hM
    have h2 : t * (8 * Φ.M * a) < ε * δ ^ 2 := (lt_div_iff₀ (by positivity)).mp h1
    have h3 : 4 * Φ.M * a * t < (ε / 2) * δ ^ 2 := by linarith
    have h4 : (4 * Φ.M * a * t) / δ ^ 2 < ε / 2 := (div_lt_iff₀ (by positivity)).mpr h3
    convert h4 using 1; ring
  linarith

/-- Endpoint limit `t → 0⁺`: `heatTrilinearProd → ∫∫ φ₁^(1/p) φ₂^(1/q) φ₃^(1/r)`. -/
theorem tendsto_heatTrilinearProd_zero (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r a₁ a₂ a₃ : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    Tendsto (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r a₁ a₂ a₃) (𝓝[>] 0)
      (𝓝 (∫ z : ℝ × ℝ, (Φ₁.φ z.1) ^ (1 / p) * (Φ₂.φ z.2) ^ (1 / q) * (Φ₃.φ (z.1 + z.2)) ^ (1 / r)
        ∂(volume.prod volume))) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set b1 := 1 / (32 * p * a₁)
  set b2 := 1 / (32 * q * a₂)
  have hb1 : 0 < b1 := by positivity
  have hb2 : 0 < b2 := by positivity
  set C1 := (Φ₁.M * Real.sqrt 2 * Real.exp (Φ₁.R ^ 2 / (8 * a₁))) ^ (1 / p)
  set C2 := (Φ₂.M * Real.sqrt 2 * Real.exp (Φ₂.R ^ 2 / (8 * a₂))) ^ (1 / q)
  set C3 := Φ₃.M ^ (1 / r)
  set bound : ℝ × ℝ → ℝ := fun z =>
    (C1 * Real.exp (-b1 * z.1 ^ 2)) * (C2 * Real.exp (-b2 * z.2 ^ 2)) * C3
  have hbound_int : Integrable bound (volume.prod volume) := by
    have h1 : Integrable (fun x : ℝ => C1 * Real.exp (-b1 * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hb1).const_mul C1
    have h2 : Integrable (fun y : ℝ => C2 * Real.exp (-b2 * y ^ 2)) :=
      (integrable_exp_neg_mul_sq hb2).const_mul C2
    exact (h1.mul_prod h2).mul_const C3
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht0
    have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht0
    have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht0
    exact (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
      (hc3.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine Eventually.of_forall fun z => ?_
    have hu1 := heatU_pos Φ₁ (p := p) ha₁ ht.1 z.1
    have hu2 := heatU_pos Φ₂ (p := q) ha₂ ht.1 z.2
    have hu3 := heatU_pos Φ₃ (p := r) ha₃ ht.1 (z.1 + z.2)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : heatU Φ₁.φ p a₁ t z.1 ≤ C1 * Real.exp (-b1 * z.1 ^ 2) := by
      unfold heatU
      have hle := heatFlow_le_gaussian_small_t Φ₁ ha₁ ht.1 ht.2.le z.1
      have hrp := Real.rpow_le_rpow (heatFlow_pos Φ₁ ha₁ ht.1 z.1).le hle (by positivity : (0 : ℝ) ≤ 1 / p)
      refine hrp.trans_eq ?_
      have hM1 := Φ₁.hM.le
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      dsimp only [C1, b1]; congr 2; field_simp [hp0.ne', ha₁.ne']
    have h2 : heatU Φ₂.φ q a₂ t z.2 ≤ C2 * Real.exp (-b2 * z.2 ^ 2) := by
      unfold heatU
      have hle := heatFlow_le_gaussian_small_t Φ₂ ha₂ ht.1 ht.2.le z.2
      have hrp := Real.rpow_le_rpow (heatFlow_pos Φ₂ ha₂ ht.1 z.2).le hle (by positivity : (0 : ℝ) ≤ 1 / q)
      refine hrp.trans_eq ?_
      have hM2 := Φ₂.hM.le
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      dsimp only [C2, b2]; congr 2; field_simp [hq0.ne', ha₂.ne']
    have h3 : heatU Φ₃.φ r a₃ t (z.1 + z.2) ≤ C3 :=
      Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht.1 _).le (heatFlow_le_M Φ₃ ha₃ ht.1 _) (by positivity)
    have hu10 := hu1.le; have hu20 := hu2.le; have hu30 := hu3.le
    have hC10 : 0 ≤ C1 := Real.rpow_nonneg (by have := Φ₁.hM.le; positivity) _
    have hC20 : 0 ≤ C2 := Real.rpow_nonneg (by have := Φ₂.hM.le; positivity) _
    dsimp only [bound]; gcongr
  · refine Eventually.of_forall fun z => ?_
    have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp
      (tendsto_heatFlow_zero Φ₁ ha₁ z.1))
    have h2 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).continuousAt.tendsto.comp
      (tendsto_heatFlow_zero Φ₂ ha₂ z.2))
    have h3 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r)).continuousAt.tendsto.comp
      (tendsto_heatFlow_zero Φ₃ ha₃ (z.1 + z.2)))
    exact (h1.mul h2).mul h3

/-! ### Part 5: Endpoint `t → ∞` and 2D Gaussian Integral -/

/-- Exact 2D Gaussian integral: for `c₁, c₂, c₃ > 0` with `c₁ + c₂ + c₃ = 1`,
`∫∫ exp(-(ξ²/c₁ + η²/c₂ + (ξ + η)²/c₃) / 4) dξ dη = 4 π √(c₁ c₂ c₃)`. -/
lemma gaussian_2d_integral {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hsum : c₁ + c₂ + c₃ = 1) :
    ∫ ξ : ℝ, ∫ η : ℝ,
      Real.exp (-(ξ ^ 2 / (4 * c₁))) * Real.exp (-(η ^ 2 / (4 * c₂))) *
        Real.exp (-((ξ + η) ^ 2 / (4 * c₃))) =
      4 * Real.pi * Real.sqrt (c₁ * c₂ * c₃) := by
  set α := (c₂ + c₃) / (4 * c₂ * c₃)
  have hα : 0 < α := by positivity
  set β := 1 / (4 * c₁ * (c₂ + c₃))
  have hβ : 0 < β := by positivity
  -- Complete the square in η for each fixed ξ
  have hinner : ∀ ξ : ℝ, ∫ η : ℝ,
      Real.exp (-(ξ ^ 2 / (4 * c₁))) * Real.exp (-(η ^ 2 / (4 * c₂))) *
        Real.exp (-((ξ + η) ^ 2 / (4 * c₃))) =
      Real.sqrt (Real.pi / α) * Real.exp (-β * ξ ^ 2) := fun ξ => by
    have hfac : ∀ η : ℝ,
        Real.exp (-(ξ ^ 2 / (4 * c₁))) * Real.exp (-(η ^ 2 / (4 * c₂))) *
          Real.exp (-((ξ + η) ^ 2 / (4 * c₃))) =
        Real.exp (-β * ξ ^ 2) * Real.exp (-α * (η + c₂ / (c₂ + c₃) * ξ) ^ 2) := fun η => by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [α, β]
      have h23 : c₂ + c₃ ≠ 0 := by linarith
      field_simp [hc₁.ne', hc₂.ne', hc₃.ne', h23]
      have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
      rw [hc1_eq]; ring
    simp_rw [hfac, integral_const_mul,
      integral_add_right_eq_self (fun u => Real.exp (-α * u ^ 2)) (c₂ / (c₂ + c₃) * ξ),
      integral_gaussian α, mul_comm]
  simp_rw [hinner, integral_const_mul, integral_gaussian β]
  have hprod : Real.sqrt (Real.pi / α) * Real.sqrt (Real.pi / β) =
      4 * Real.pi * Real.sqrt (c₁ * c₂ * c₃) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Real.pi / α * (Real.pi / β) = (4 * Real.pi) ^ 2 * (c₁ * c₂ * c₃) := by
      dsimp only [α, β]
      have h23 : c₂ + c₃ ≠ 0 := by linarith
      field_simp [hc₁.ne', hc₂.ne', hc₃.ne', h23]
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  exact hprod

/-- Algebraic identity relating the `t → ∞` Gaussian prefactor to `youngConst p * youngConst q * youngConst r`. -/
lemma youngConst_factor_eq {s : ℝ} (hs : 1 < s) :
    let c := 1 - 1 / s
    let a := c / s
    a ^ (-(1 : ℝ) / (2 * s)) * Real.sqrt c = youngConst s := by
  intro c a
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  have hc0 : 0 < c := by dsimp only [c]; rw [sub_pos, div_lt_one hs0]; exact hs
  have ha0 : 0 < a := div_pos hc0 hs0
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.sqrt_pos.mpr hc0)))
    (Set.mem_Ioi.2 (youngConst_pos hs)) ?_
  unfold youngConst
  rw [Real.log_mul (Real.rpow_pos_of_pos ha0 _).ne' (Real.sqrt_pos.mpr hc0).ne',
    Real.log_rpow ha0, Real.sqrt_eq_rpow, Real.log_rpow hc0,
    Real.log_rpow (div_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos (div_pos hs0 hsm) _)),
    Real.log_div (Real.rpow_pos_of_pos hs0 _).ne' (Real.rpow_pos_of_pos (div_pos hs0 hsm) _).ne',
    Real.log_rpow hs0, Real.log_rpow (div_pos hs0 hsm)]
  have hc_eq : c = (s - 1) / s := by dsimp only [c]; field_simp [hs0.ne']
  have ha_eq : a = c / s := rfl
  rw [ha_eq, Real.log_div hc0.ne' hs0.ne', hc_eq, Real.log_div hsm.ne' hs0.ne',
    Real.log_div hs0.ne' hsm.ne']
  field_simp [hs0.ne', hsm.ne']; ring

set_option maxHeartbeats 800000 in
/-- Endpoint limit `t → ∞`: `heatTrilinearProd → C_p C_q C_r (∫ Φ₁)^(1/p) (∫ Φ₂)^(1/q) (∫ Φ₃)^(1/r)`. -/
theorem tendsto_heatTrilinearProd_atTop (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2) :
    let c₁ := 1 - 1 / p
    let c₂ := 1 - 1 / q
    let c₃ := 1 - 1 / r
    Tendsto (heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r (c₁ / p) (c₂ / q) (c₃ / r)) atTop
      (𝓝 (youngConst p * youngConst q * youngConst r *
        (∫ w : ℝ, Φ₁.φ w) ^ (1 / p) * (∫ w : ℝ, Φ₂.φ w) ^ (1 / q) * (∫ w : ℝ, Φ₃.φ w) ^ (1 / r))) := by
  intro c₁ c₂ c₃
  set a₁ := c₁ / p
  set a₂ := c₂ / q
  set a₃ := c₃ / r
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; rw [sub_pos, div_lt_one hp0]; exact hp
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; rw [sub_pos, div_lt_one hq0]; exact hq
  have hc₃ : 0 < c₃ := by dsimp only [c₃]; rw [sub_pos, div_lt_one hr0]; exact hr
  have ha₁ : 0 < a₁ := div_pos hc₁ hp0
  have ha₂ : 0 < a₂ := div_pos hc₂ hq0
  have ha₃ : 0 < a₃ := div_pos hc₃ hr0
  have hc_sum : c₁ + c₂ + c₃ = 1 := by dsimp only [c₁, c₂, c₃]; linarith
  -- Rescaled heat flow `V_i(t, ξ) := t^(1/2) * heatFlow Φ_i a_i t (√t * ξ)`
  set V : SmoothTestFn → ℝ → ℝ → ℝ → ℝ := fun Φ a t ξ =>
    (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
      ∫ w : ℝ, Real.exp (-((ξ - w / Real.sqrt t) ^ 2) / (4 * a)) * Φ.φ w
  have hV_eq : ∀ (Φ : SmoothTestFn) {a t : ℝ}, 0 < a → 0 < t → ∀ ξ : ℝ,
      heatFlow Φ.φ a t (Real.sqrt t * ξ) = t ^ (-(1 : ℝ) / 2) * V Φ a t ξ := by
    intro Φ a t ha ht ξ
    unfold heatFlow heatKernel
    dsimp only [V]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext w
    have hpow : (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) =
        t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) := by
      rw [show 4 * Real.pi * (a * t) = (4 * Real.pi * a) * t by ring,
        Real.mul_rpow (by positivity) ht.le, mul_comm]
    have hexp : -((Real.sqrt t * ξ - w) ^ 2) / (4 * (a * t)) =
        -((ξ - w / Real.sqrt t) ^ 2) / (4 * a) := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [ha.ne', ht.ne', hrt]
      rw [show Real.sqrt t ^ 2 = t by exact hsq]; ring
    rw [hpow, hexp]; ring
  -- Rewrite `heatTrilinearProd ... t` via substitution `(x, y) = (√t ξ, √t η)` for `t > 0`
  have hchange : ∀ t : ℝ, 0 < t →
      heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r a₁ a₂ a₃ t =
      ∫ z : ℝ × ℝ, (V Φ₁ a₁ t z.1) ^ (1 / p) * (V Φ₂ a₂ t z.2) ^ (1 / q) *
        (V Φ₃ a₃ t (z.1 + z.2)) ^ (1 / r) ∂(volume.prod volume) := fun t ht => by
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    -- First show integrability of original integrand so we can use `integral_prod`
    have hint_orig : Integrable (fun z : ℝ × ℝ =>
        heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2))
        (volume.prod volume) := by
      have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht
      have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht
      have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht
      have hm : AEStronglyMeasurable (fun z : ℝ × ℝ =>
          heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2))
          (volume.prod volume) :=
        (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
          (hc3.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
      set hK1 := ((4 * Real.pi * (a₁ * (t / 2))) ^ (-(1 : ℝ) / 2) *
          Real.exp (Φ₁.R ^ 2 / (4 * (a₁ * (t / 2)))) * (∫ w : ℝ, Φ₁.φ w)) ^ (1 / p)
      set hK2 := ((4 * Real.pi * (a₂ * (t / 2))) ^ (-(1 : ℝ) / 2) *
          Real.exp (Φ₂.R ^ 2 / (4 * (a₂ * (t / 2)))) * (∫ w : ℝ, Φ₂.φ w)) ^ (1 / q)
      refine (integrable_prod_poly4_gaussian (b1 := 1 / (12 * p * (a₁ * t)))
        (b2 := 1 / (12 * q * (a₂ * t))) (by positivity) (by positivity)
        (hK1 * hK2 * Φ₃.M ^ (1 / r))).mono' hm (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (heatU_pos Φ₁ ha₁ ht z.1).le
        (heatU_pos Φ₂ ha₂ ht z.2).le) (heatU_pos Φ₃ ha₃ ht (z.1 + z.2)).le)]
      have h1 := heatU_le_gaussian_uniform Φ₁ hp0 ha₁ ht (u := t) (by linarith) (by linarith) z.1
      have h2 := heatU_le_gaussian_uniform Φ₂ hq0 ha₂ ht (u := t) (by linarith) (by linarith) z.2
      have h3 : heatU Φ₃.φ r a₃ t (z.1 + z.2) ≤ Φ₃.M ^ (1 / r) :=
        Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht _).le (heatFlow_le_M Φ₃ ha₃ ht _) (by positivity)
      have hge1 : (1 : ℝ) ≤ (1 + |z.1| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.1|]
      have hge2 : (1 : ℝ) ≤ (1 + |z.2| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.2|]
      have hK10 : 0 ≤ hK1 := Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) Φ₁.int_pos.le) _
      have hK20 : 0 ≤ hK2 := Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) Φ₂.int_pos.le) _
      have hM30 : 0 ≤ Φ₃.M ^ (1 / r) := Real.rpow_nonneg Φ₃.hM.le _
      have hu10 := (heatU_pos Φ₁ (p := p) ha₁ ht z.1).le
      have hu20 := (heatU_pos Φ₂ (p := q) ha₂ ht z.2).le
      have hu30 := (heatU_pos Φ₃ (p := r) ha₃ ht (z.1 + z.2)).le
      calc heatU Φ₁.φ p a₁ t z.1 * heatU Φ₂.φ q a₂ t z.2 * heatU Φ₃.φ r a₃ t (z.1 + z.2)
          ≤ (hK1 * Real.exp (-(1 / (12 * p * (a₁ * t))) * z.1 ^ 2)) *
            (hK2 * Real.exp (-(1 / (12 * q * (a₂ * t))) * z.2 ^ 2)) * Φ₃.M ^ (1 / r) := by gcongr
        _ = hK1 * hK2 * Φ₃.M ^ (1 / r) *
            (1 * Real.exp (-(1 / (12 * p * (a₁ * t))) * z.1 ^ 2) *
              (1 * Real.exp (-(1 / (12 * q * (a₂ * t))) * z.2 ^ 2))) := by ring
        _ ≤ hK1 * hK2 * Φ₃.M ^ (1 / r) *
            ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-(1 / (12 * p * (a₁ * t))) * z.1 ^ 2) *
              ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-(1 / (12 * q * (a₂ * t))) * z.2 ^ 2))) := by gcongr
    -- Substitute `(x, y) = (√t ξ, √t η)` via `Measure.integral_comp_mul_left`
    have hV_pos : ∀ (Φ : SmoothTestFn) {a : ℝ}, 0 < a → ∀ ξ, 0 < V Φ a t ξ := by
      intro Φ a ha ξ
      have := heatFlow_pos Φ ha ht (Real.sqrt t * ξ)
      rw [hV_eq Φ ha ht ξ] at this
      exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos ht _).le
    have hpt_eq : ∀ z : ℝ × ℝ,
        t * (heatU Φ₁.φ p a₁ t (Real.sqrt t * z.1) * heatU Φ₂.φ q a₂ t (Real.sqrt t * z.2) *
          heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2)) =
        (V Φ₁ a₁ t z.1) ^ (1 / p) * (V Φ₂ a₂ t z.2) ^ (1 / q) * (V Φ₃ a₃ t (z.1 + z.2)) ^ (1 / r) := fun z => by
      unfold heatU
      rw [← mul_add, hV_eq Φ₁ ha₁ ht z.1, hV_eq Φ₂ ha₂ ht z.2, hV_eq Φ₃ ha₃ ht (z.1 + z.2),
        Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (hV_pos Φ₁ ha₁ z.1).le,
        Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (hV_pos Φ₂ ha₂ z.2).le,
        Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (hV_pos Φ₃ ha₃ (z.1 + z.2)).le,
        ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
      have ht_cancel : t * (t ^ (-(1 : ℝ) / 2 * (1 / p)) * t ^ (-(1 : ℝ) / 2 * (1 / q)) *
          t ^ (-(1 : ℝ) / 2 * (1 / r))) = 1 := by
        have hexp : 1 + (-(1 : ℝ) / 2 * (1 / p) + -(1 : ℝ) / 2 * (1 / q) + -(1 : ℝ) / 2 * (1 / r)) = 0 := by
          have : -(1 : ℝ) / 2 * (1 / p) + -(1 : ℝ) / 2 * (1 / q) + -(1 : ℝ) / 2 * (1 / r) =
              -(1 / 2) * (1 / p + 1 / q + 1 / r) := by ring
          rw [this, hsum]; ring
        have ht1 : t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        conv_lhs => arg 1; rw [ht1]
        rw [← Real.rpow_add ht, hexp, Real.rpow_zero]
      calc t * (t ^ (-(1 : ℝ) / 2 * (1 / p)) * V Φ₁ a₁ t z.1 ^ (1 / p) *
            (t ^ (-(1 : ℝ) / 2 * (1 / q)) * V Φ₂ a₂ t z.2 ^ (1 / q)) *
            (t ^ (-(1 : ℝ) / 2 * (1 / r)) * V Φ₃ a₃ t (z.1 + z.2) ^ (1 / r)))
          = (t * (t ^ (-(1 : ℝ) / 2 * (1 / p)) * t ^ (-(1 : ℝ) / 2 * (1 / q)) *
              t ^ (-(1 : ℝ) / 2 * (1 / r)))) *
            (V Φ₁ a₁ t z.1 ^ (1 / p) * V Φ₂ a₂ t z.2 ^ (1 / q) * V Φ₃ a₃ t (z.1 + z.2) ^ (1 / r)) := by ring
        _ = V Φ₁ a₁ t z.1 ^ (1 / p) * V Φ₂ a₂ t z.2 ^ (1 / q) * V Φ₃ a₃ t (z.1 + z.2) ^ (1 / r) := by
            rw [ht_cancel, one_mul]
    have hmp : Integrable (fun z : ℝ × ℝ =>
        (V Φ₁ a₁ t z.1) ^ (1 / p) * (V Φ₂ a₂ t z.2) ^ (1 / q) * (V Φ₃ a₃ t (z.1 + z.2)) ^ (1 / r))
        (volume.prod volume) := by
      have hscale : Integrable (fun z : ℝ × ℝ =>
          heatU Φ₁.φ p a₁ t (Real.sqrt t * z.1) * heatU Φ₂.φ q a₂ t (Real.sqrt t * z.2) *
            heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2)) (volume.prod volume) := by
        have hm : AEStronglyMeasurable (fun z : ℝ × ℝ =>
            heatU Φ₁.φ p a₁ t (Real.sqrt t * z.1) * heatU Φ₂.φ q a₂ t (Real.sqrt t * z.2) *
              heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2)) (volume.prod volume) := by
          have hc1 := continuous_heatU_x Φ₁ (p := p) ha₁ ht
          have hc2 := continuous_heatU_x Φ₂ (p := q) ha₂ ht
          have hc3 := continuous_heatU_x Φ₃ (p := r) ha₃ ht
          exact (((hc1.comp (continuous_const.mul continuous_fst)).mul
            (hc2.comp (continuous_const.mul continuous_snd))).mul
            (hc3.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
        set hK1 := ((4 * Real.pi * (a₁ * (t / 2))) ^ (-(1 : ℝ) / 2) *
            Real.exp (Φ₁.R ^ 2 / (4 * (a₁ * (t / 2)))) * (∫ w : ℝ, Φ₁.φ w)) ^ (1 / p)
        set hK2 := ((4 * Real.pi * (a₂ * (t / 2))) ^ (-(1 : ℝ) / 2) *
            Real.exp (Φ₂.R ^ 2 / (4 * (a₂ * (t / 2)))) * (∫ w : ℝ, Φ₂.φ w)) ^ (1 / q)
        refine (integrable_prod_poly4_gaussian (b1 := 1 / (12 * p * a₁))
          (b2 := 1 / (12 * q * a₂)) (by positivity) (by positivity)
          (hK1 * hK2 * Φ₃.M ^ (1 / r))).mono' hm (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (heatU_pos Φ₁ ha₁ ht _).le
          (heatU_pos Φ₂ ha₂ ht _).le) (heatU_pos Φ₃ ha₃ ht _).le)]
        have h1 := heatU_le_gaussian_uniform Φ₁ hp0 ha₁ ht (u := t) (by linarith) (by linarith) (Real.sqrt t * z.1)
        have h2 := heatU_le_gaussian_uniform Φ₂ hq0 ha₂ ht (u := t) (by linarith) (by linarith) (Real.sqrt t * z.2)
        have h3 : heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2) ≤ Φ₃.M ^ (1 / r) :=
          Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht _).le (heatFlow_le_M Φ₃ ha₃ ht _) (by positivity)
        have hsq1 : -(1 / (12 * p * (a₁ * t))) * (Real.sqrt t * z.1) ^ 2 = -(1 / (12 * p * a₁)) * z.1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [hp0.ne', ha₁.ne', ht.ne']
        have hsq2 : -(1 / (12 * q * (a₂ * t))) * (Real.sqrt t * z.2) ^ 2 = -(1 / (12 * q * a₂)) * z.2 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [hq0.ne', ha₂.ne', ht.ne']
        rw [hsq1] at h1; rw [hsq2] at h2
        have hge1 : (1 : ℝ) ≤ (1 + |z.1| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.1|]
        have hge2 : (1 : ℝ) ≤ (1 + |z.2| ^ 2) ^ 2 := by nlinarith [sq_nonneg |z.2|]
        have hK10 : 0 ≤ hK1 := Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) Φ₁.int_pos.le) _
        have hK20 : 0 ≤ hK2 := Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) Φ₂.int_pos.le) _
        have hM30 : 0 ≤ Φ₃.M ^ (1 / r) := Real.rpow_nonneg Φ₃.hM.le _
        have hu10 := (heatU_pos Φ₁ (p := p) ha₁ ht (Real.sqrt t * z.1)).le
        have hu20 := (heatU_pos Φ₂ (p := q) ha₂ ht (Real.sqrt t * z.2)).le
        have hu30 := (heatU_pos Φ₃ (p := r) ha₃ ht (Real.sqrt t * z.1 + Real.sqrt t * z.2)).le
        calc heatU Φ₁.φ p a₁ t (Real.sqrt t * z.1) * heatU Φ₂.φ q a₂ t (Real.sqrt t * z.2) *
              heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2)
            ≤ (hK1 * Real.exp (-(1 / (12 * p * a₁)) * z.1 ^ 2)) *
              (hK2 * Real.exp (-(1 / (12 * q * a₂)) * z.2 ^ 2)) * Φ₃.M ^ (1 / r) := by gcongr
          _ = hK1 * hK2 * Φ₃.M ^ (1 / r) *
              (1 * Real.exp (-(1 / (12 * p * a₁)) * z.1 ^ 2) *
                (1 * Real.exp (-(1 / (12 * q * a₂)) * z.2 ^ 2))) := by ring
          _ ≤ hK1 * hK2 * Φ₃.M ^ (1 / r) *
              ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-(1 / (12 * p * a₁)) * z.1 ^ 2) *
                ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-(1 / (12 * q * a₂)) * z.2 ^ 2))) := by gcongr
      have heq_fn : (fun z : ℝ × ℝ => (V Φ₁ a₁ t z.1) ^ (1 / p) * (V Φ₂ a₂ t z.2) ^ (1 / q) *
          (V Φ₃ a₃ t (z.1 + z.2)) ^ (1 / r)) =
          fun z => t * (heatU Φ₁.φ p a₁ t (Real.sqrt t * z.1) * heatU Φ₂.φ q a₂ t (Real.sqrt t * z.2) *
            heatU Φ₃.φ r a₃ t (Real.sqrt t * z.1 + Real.sqrt t * z.2)) := by
        funext z; exact (hpt_eq z).symm
      rw [heq_fn]; exact hscale.const_mul t
    unfold heatTrilinearProd
    rw [integral_prod _ hint_orig, integral_prod _ hmp]
    have hsub_y : ∀ x : ℝ, (∫ y : ℝ, heatU Φ₁.φ p a₁ t x * heatU Φ₂.φ q a₂ t y * heatU Φ₃.φ r a₃ t (x + y)) =
        Real.sqrt t * ∫ η : ℝ, heatU Φ₁.φ p a₁ t x * heatU Φ₂.φ q a₂ t (Real.sqrt t * η) *
          heatU Φ₃.φ r a₃ t (x + Real.sqrt t * η) := fun x => by
      have h1 := Measure.integral_comp_mul_left
        (fun y => heatU Φ₁.φ p a₁ t x * heatU Φ₂.φ q a₂ t y * heatU Φ₃.φ r a₃ t (x + y)) (Real.sqrt t)
      rw [abs_of_pos (inv_pos.mpr hrt), smul_eq_mul] at h1
      have hmul := congrArg (fun z => Real.sqrt t * z) h1
      rw [← mul_assoc, mul_inv_cancel₀ hrt.ne', one_mul] at hmul
      exact hmul.symm
    simp_rw [hsub_y, integral_const_mul]
    have hsub_x := Measure.integral_comp_mul_left
      (fun x => ∫ η : ℝ, heatU Φ₁.φ p a₁ t x * heatU Φ₂.φ q a₂ t (Real.sqrt t * η) *
        heatU Φ₃.φ r a₃ t (x + Real.sqrt t * η)) (Real.sqrt t)
    rw [abs_of_pos (inv_pos.mpr hrt), smul_eq_mul] at hsub_x
    have h3 : (∫ x : ℝ, ∫ η : ℝ, heatU Φ₁.φ p a₁ t x * heatU Φ₂.φ q a₂ t (Real.sqrt t * η) *
          heatU Φ₃.φ r a₃ t (x + Real.sqrt t * η)) =
        Real.sqrt t * ∫ ξ : ℝ, ∫ η : ℝ, heatU Φ₁.φ p a₁ t (Real.sqrt t * ξ) *
          heatU Φ₂.φ q a₂ t (Real.sqrt t * η) *
          heatU Φ₃.φ r a₃ t (Real.sqrt t * ξ + Real.sqrt t * η) := by
      have hmul := congrArg (fun z => Real.sqrt t * z) hsub_x
      rw [← mul_assoc, mul_inv_cancel₀ hrt.ne', one_mul] at hmul
      exact hmul.symm
    rw [h3, ← mul_assoc, Real.mul_self_sqrt ht.le, ← integral_const_mul]
    congr 1; funext ξ
    rw [← integral_const_mul]
    congr 1; funext η
    exact hpt_eq (ξ, η)
  -- Apply DCT to the rescaled integral on `[1, ∞)`!
  have hV_bound : ∀ (Φ : SmoothTestFn) {a t : ℝ}, 0 < a → 1 ≤ t → ∀ ξ : ℝ,
      V Φ a t ξ ≤ (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * a)) *
        (∫ w : ℝ, Φ.φ w) * Real.exp (-(ξ ^ 2) / (8 * a)) := by
    intro Φ a t ha ht1 ξ
    have ht0 : 0 < t := by linarith
    have h1 := heatFlow_le_gaussian Φ ha ht0 (Real.sqrt t * ξ)
    rw [hV_eq Φ ha ht0 ξ] at h1
    have hpow : (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) =
        t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) := by
      rw [show 4 * Real.pi * (a * t) = (4 * Real.pi * a) * t by ring,
        Real.mul_rpow (by positivity) ht0.le, mul_comm]
    have hexpR : Real.exp (Φ.R ^ 2 / (4 * (a * t))) ≤ Real.exp (Φ.R ^ 2 / (4 * a)) := by
      refine Real.exp_le_exp.mpr ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have hexpx : -((Real.sqrt t * ξ) ^ 2) / (8 * (a * t)) = -(ξ ^ 2) / (8 * a) := by
      rw [mul_pow, Real.sq_sqrt ht0.le]; field_simp [ha.ne', ht0.ne']
    rw [hpow, hexpx] at h1
    have ht_pos : 0 < t ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    have h2 : t ^ (-(1 : ℝ) / 2) * V Φ a t ξ ≤
        t ^ (-(1 : ℝ) / 2) * ((4 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * a)) *
          (∫ w : ℝ, Φ.φ w) * Real.exp (-(ξ ^ 2) / (8 * a))) := by
      refine h1.trans ?_
      have hint0 := Φ.int_pos.le
      calc t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
            Real.exp (Φ.R ^ 2 / (4 * (a * t))) * (∫ w : ℝ, Φ.φ w) * Real.exp (-(ξ ^ 2) / (8 * a))
          ≤ t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
            Real.exp (Φ.R ^ 2 / (4 * a)) * (∫ w : ℝ, Φ.φ w) * Real.exp (-(ξ ^ 2) / (8 * a)) := by gcongr
        _ = t ^ (-(1 : ℝ) / 2) * ((4 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * a)) *
            (∫ w : ℝ, Φ.φ w) * Real.exp (-(ξ ^ 2) / (8 * a))) := by ring
    exact le_of_mul_le_mul_left h2 ht_pos
  have hV_lim : ∀ (Φ : SmoothTestFn) {a : ℝ}, 0 < a → ∀ ξ : ℝ,
      Tendsto (fun t => V Φ a t ξ) atTop
        (𝓝 ((4 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (-(ξ ^ 2) / (4 * a)) * ∫ w : ℝ, Φ.φ w)) := by
    intro Φ a ha ξ
    dsimp only [V]
    have hint_lim : Tendsto (fun t : ℝ => ∫ w : ℝ, Real.exp (-((ξ - w / Real.sqrt t) ^ 2) / (4 * a)) * Φ.φ w)
        atTop (𝓝 (∫ w : ℝ, Real.exp (-(ξ ^ 2) / (4 * a)) * Φ.φ w)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w => Φ.φ w) ?_ ?_ Φ.integrable ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
        have hΦ := Φ.cont; exact (by fun_prop : Continuous fun w => Real.exp (-((ξ - w / Real.sqrt t) ^ 2) / (4 * a)) * Φ.φ w).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
        refine Eventually.of_forall fun w => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Φ.nonneg w))]
        have hexp : Real.exp (-((ξ - w / Real.sqrt t) ^ 2) / (4 * a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith [Φ.nonneg w]
      · refine Eventually.of_forall fun w => ?_
        have hrt : Tendsto (fun t : ℝ => Real.sqrt t) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun t ht =>
            (le_max_left b 0).trans (by rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt ht)⟩
        have hdiv : Tendsto (fun t : ℝ => w / Real.sqrt t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hrt
        have hsub : Tendsto (fun t : ℝ => ξ - w / Real.sqrt t) atTop (𝓝 ξ) := by
          simpa using tendsto_const_nhds.sub hdiv
        have hsq := (hsub.pow 2).neg.div_const (4 * a)
        exact ((Real.continuous_exp.continuousAt.tendsto.comp hsq).mul_const (Φ.φ w))
    rw [integral_const_mul] at hint_lim
    simpa [mul_assoc] using hint_lim.const_mul ((4 * Real.pi * a) ^ (-(1 : ℝ) / 2))
  -- Apply DCT on `atTop`
  set B1 := ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₁.R ^ 2 / (4 * a₁)) * ∫ w, Φ₁.φ w) ^ (1 / p)
  set B2 := ((4 * Real.pi * a₂) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₂.R ^ 2 / (4 * a₂)) * ∫ w, Φ₂.φ w) ^ (1 / q)
  set B3 := ((4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₃.R ^ 2 / (4 * a₃)) * ∫ w, Φ₃.φ w) ^ (1 / r)
  set gbound : ℝ × ℝ → ℝ := fun z =>
    (B1 * Real.exp (-(1 / (8 * p * a₁)) * z.1 ^ 2)) *
    (B2 * Real.exp (-(1 / (8 * q * a₂)) * z.2 ^ 2)) * B3
  have hgbound_int : Integrable gbound (volume.prod volume) := by
    have h1 := (integrable_exp_neg_mul_sq (b := 1 / (8 * p * a₁)) (by positivity)).const_mul B1
    have h2 := (integrable_exp_neg_mul_sq (b := 1 / (8 * q * a₂)) (by positivity)).const_mul B2
    exact (h1.mul_prod h2).mul_const B3
  have hlim_rescaled : Tendsto (fun t : ℝ =>
      ∫ z : ℝ × ℝ, (V Φ₁ a₁ t z.1) ^ (1 / p) * (V Φ₂ a₂ t z.2) ^ (1 / q) *
        (V Φ₃ a₃ t (z.1 + z.2)) ^ (1 / r) ∂(volume.prod volume)) atTop
      (𝓝 (∫ z : ℝ × ℝ,
        ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.1 ^ 2) / (4 * a₁)) * ∫ w, Φ₁.φ w) ^ (1 / p) *
        ((4 * Real.pi * a₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / (4 * a₂)) * ∫ w, Φ₂.φ w) ^ (1 / q) *
        ((4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (-((z.1 + z.2) ^ 2) / (4 * a₃)) * ∫ w, Φ₃.φ w) ^ (1 / r)
        ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence gbound ?_ ?_ hgbound_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      have hmeas_V : ∀ (Φ : SmoothTestFn) {a s : ℝ}, 0 < a → Continuous (fun ξ => (V Φ a t ξ) ^ (1 / s)) := by
        intro Φ a s ha
        have h1 : (fun ξ => (V Φ a t ξ) ^ (1 / s)) =
            fun ξ => (t ^ ((1 : ℝ) / 2) * heatFlow Φ.φ a t (Real.sqrt t * ξ)) ^ (1 / s) := by
          funext ξ
          rw [hV_eq Φ ha ht0 ξ, ← mul_assoc, ← Real.rpow_add ht0]
          norm_num
        rw [h1]
        have hcv : Continuous (fun ξ => heatFlow Φ.φ a t (Real.sqrt t * ξ)) :=
          (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ ha ht0 x).continuousAt).comp
            (continuous_const.mul continuous_id)
        have hpos : ∀ ξ, t ^ ((1 : ℝ) / 2) * heatFlow Φ.φ a t (Real.sqrt t * ξ) ≠ 0 :=
          fun ξ => (mul_pos (Real.rpow_pos_of_pos ht0 _) (heatFlow_pos Φ ha ht0 _)).ne'
        exact (continuous_const.mul hcv).rpow continuous_const (fun ξ => Or.inl (hpos ξ))
      exact ((((hmeas_V Φ₁ (s := p) ha₁).comp continuous_fst).mul
        ((hmeas_V Φ₂ (s := q) ha₂).comp continuous_snd)).mul
        ((hmeas_V Φ₃ (s := r) ha₃).comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      refine Eventually.of_forall fun z => ?_
      have hv1 : 0 < V Φ₁ a₁ t z.1 := by
        have := heatFlow_pos Φ₁ ha₁ ht0 (Real.sqrt t * z.1)
        rw [hV_eq Φ₁ ha₁ ht0 z.1] at this
        exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos ht0 _).le
      have hv2 : 0 < V Φ₂ a₂ t z.2 := by
        have := heatFlow_pos Φ₂ ha₂ ht0 (Real.sqrt t * z.2)
        rw [hV_eq Φ₂ ha₂ ht0 z.2] at this
        exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos ht0 _).le
      have hv3 : 0 < V Φ₃ a₃ t (z.1 + z.2) := by
        have := heatFlow_pos Φ₃ ha₃ ht0 (Real.sqrt t * (z.1 + z.2))
        rw [hV_eq Φ₃ ha₃ ht0 (z.1 + z.2)] at this
        exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos ht0 _).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : V Φ₁ a₁ t z.1 ^ (1 / p) ≤ B1 * Real.exp (-(1 / (8 * p * a₁)) * z.1 ^ 2) := by
        have hle := hV_bound Φ₁ ha₁ ht1 z.1
        have hrp := Real.rpow_le_rpow hv1.le hle (by positivity : (0 : ℝ) ≤ 1 / p)
        refine hrp.trans_eq ?_
        have hint1 := Φ₁.int_pos.le
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        dsimp only [B1]; congr 2; field_simp [hp0.ne', ha₁.ne']
      have h2 : V Φ₂ a₂ t z.2 ^ (1 / q) ≤ B2 * Real.exp (-(1 / (8 * q * a₂)) * z.2 ^ 2) := by
        have hle := hV_bound Φ₂ ha₂ ht1 z.2
        have hrp := Real.rpow_le_rpow hv2.le hle (by positivity : (0 : ℝ) ≤ 1 / q)
        refine hrp.trans_eq ?_
        have hint2 := Φ₂.int_pos.le
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        dsimp only [B2]; congr 2; field_simp [hq0.ne', ha₂.ne']
      have h3 : V Φ₃ a₃ t (z.1 + z.2) ^ (1 / r) ≤ B3 := by
        have hle := hV_bound Φ₃ ha₃ ht1 (z.1 + z.2)
        have hexp : Real.exp (-((z.1 + z.2) ^ 2) / (8 * a₃)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hle' : V Φ₃ a₃ t (z.1 + z.2) ≤
            (4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₃.R ^ 2 / (4 * a₃)) * ∫ w, Φ₃.φ w := by
          have hint3 := Φ₃.int_pos.le
          have hpos_pref : 0 ≤ (4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₃.R ^ 2 / (4 * a₃)) * ∫ w, Φ₃.φ w :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hint3
          nlinarith only [hle, hexp, hpos_pref]
        exact Real.rpow_le_rpow hv3.le hle' (by positivity)
      have hv10 := hv1.le; have hv20 := hv2.le; have hv30 := hv3.le
      have hB10 : 0 ≤ B1 := Real.rpow_nonneg (by have := Φ₁.int_pos.le; positivity) _
      have hB20 : 0 ≤ B2 := Real.rpow_nonneg (by have := Φ₂.int_pos.le; positivity) _
      dsimp only [gbound]; gcongr
    · refine Eventually.of_forall fun z => ?_
      have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp
        (hV_lim Φ₁ ha₁ z.1))
      have h2 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).continuousAt.tendsto.comp
        (hV_lim Φ₂ ha₂ z.2))
      have h3 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r)).continuousAt.tendsto.comp
        (hV_lim Φ₃ ha₃ (z.1 + z.2)))
      exact (h1.mul h2).mul h3
  -- Evaluate the limiting Gaussian integral
  have hlim_val :
      ∫ z : ℝ × ℝ,
        ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.1 ^ 2) / (4 * a₁)) * ∫ w, Φ₁.φ w) ^ (1 / p) *
        ((4 * Real.pi * a₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / (4 * a₂)) * ∫ w, Φ₂.φ w) ^ (1 / q) *
        ((4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (-((z.1 + z.2) ^ 2) / (4 * a₃)) * ∫ w, Φ₃.φ w) ^ (1 / r)
        ∂(volume.prod volume) =
      youngConst p * youngConst q * youngConst r *
        (∫ w : ℝ, Φ₁.φ w) ^ (1 / p) * (∫ w : ℝ, Φ₂.φ w) ^ (1 / q) * (∫ w : ℝ, Φ₃.φ w) ^ (1 / r) := by
    have hsplit : ∀ z : ℝ × ℝ,
        ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.1 ^ 2) / (4 * a₁)) * ∫ w, Φ₁.φ w) ^ (1 / p) *
        ((4 * Real.pi * a₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / (4 * a₂)) * ∫ w, Φ₂.φ w) ^ (1 / q) *
        ((4 * Real.pi * a₃) ^ (-(1 : ℝ) / 2) * Real.exp (-((z.1 + z.2) ^ 2) / (4 * a₃)) * ∫ w, Φ₃.φ w) ^ (1 / r) =
        ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi * a₂) ^ (-(1 : ℝ) / (2 * q)) *
          (4 * Real.pi * a₃) ^ (-(1 : ℝ) / (2 * r)) *
          (∫ w, Φ₁.φ w) ^ (1 / p) * (∫ w, Φ₂.φ w) ^ (1 / q) * (∫ w, Φ₃.φ w) ^ (1 / r)) *
        (Real.exp (-(z.1 ^ 2 / (4 * c₁))) * Real.exp (-(z.2 ^ 2 / (4 * c₂))) *
          Real.exp (-((z.1 + z.2) ^ 2 / (4 * c₃)))) := fun z => by
      have hint1 := Φ₁.int_pos.le; have hint2 := Φ₂.int_pos.le; have hint3 := Φ₃.int_pos.le
      rw [Real.mul_rpow (by positivity) hint1, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) hint2, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) hint3, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
      have he1 : -(z.1 ^ 2) / (4 * a₁) * (1 / p) = -(z.1 ^ 2 / (4 * c₁)) := by
        dsimp only [a₁]; field_simp [hp0.ne', hc₁.ne']
      have he2 : -(z.2 ^ 2) / (4 * a₂) * (1 / q) = -(z.2 ^ 2 / (4 * c₂)) := by
        dsimp only [a₂]; field_simp [hq0.ne', hc₂.ne']
      have he3 : -((z.1 + z.2) ^ 2) / (4 * a₃) * (1 / r) = -((z.1 + z.2) ^ 2 / (4 * c₃)) := by
        dsimp only [a₃]; field_simp [hr0.ne', hc₃.ne']
      have hp1 : -(1 : ℝ) / 2 * (1 / p) = -(1 : ℝ) / (2 * p) := by ring
      have hp2 : -(1 : ℝ) / 2 * (1 / q) = -(1 : ℝ) / (2 * q) := by ring
      have hp3 : -(1 : ℝ) / 2 * (1 / r) = -(1 : ℝ) / (2 * r) := by ring
      rw [he1, he2, he3, hp1, hp2, hp3]; ring
    simp_rw [hsplit, integral_const_mul]
    have hint_g2 : Integrable (fun z : ℝ × ℝ =>
        Real.exp (-(z.1 ^ 2 / (4 * c₁))) * Real.exp (-(z.2 ^ 2 / (4 * c₂))) *
          Real.exp (-((z.1 + z.2) ^ 2 / (4 * c₃)))) (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * c₁)) * x ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have h2 : Integrable (fun y : ℝ => Real.exp (-(1 / (4 * c₂)) * y ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      refine (h1.mul_prod h2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : Real.exp (-((z.1 + z.2) ^ 2 / (4 * c₃))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
      have he1 : -(z.1 ^ 2 / (4 * c₁)) = -(1 / (4 * c₁)) * z.1 ^ 2 := by ring
      have he2 : -(z.2 ^ 2 / (4 * c₂)) = -(1 / (4 * c₂)) * z.2 ^ 2 := by ring
      rw [he1, he2]
      nlinarith [mul_pos (Real.exp_pos (-(1 / (4 * c₁)) * z.1 ^ 2)) (Real.exp_pos (-(1 / (4 * c₂)) * z.2 ^ 2))]
    rw [integral_prod _ hint_g2, gaussian_2d_integral hc₁ hc₂ hc₃ hc_sum]
    -- Simplify the 4π and a_i powers
    have h4pi : (4 * Real.pi * a₁) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi * a₂) ^ (-(1 : ℝ) / (2 * q)) *
        (4 * Real.pi * a₃) ^ (-(1 : ℝ) / (2 * r)) * (4 * Real.pi * Real.sqrt (c₁ * c₂ * c₃)) =
        youngConst p * youngConst q * youngConst r := by
      rw [Real.mul_rpow (by positivity) ha₁.le, Real.mul_rpow (by positivity) ha₂.le,
        Real.mul_rpow (by positivity) ha₃.le,
        Real.sqrt_mul (mul_nonneg hc₁.le hc₂.le), Real.sqrt_mul hc₁.le]
      have hpi_cancel : (4 * Real.pi) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi) ^ (-(1 : ℝ) / (2 * q)) *
          (4 * Real.pi) ^ (-(1 : ℝ) / (2 * r)) * (4 * Real.pi) = 1 := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
          ← Real.rpow_add_one (by positivity : (4 * Real.pi) ≠ 0)]
        have hexp : -(1 : ℝ) / (2 * p) + -(1 : ℝ) / (2 * q) + -(1 : ℝ) / (2 * r) + 1 = 0 := by
          have h2 : -(1 : ℝ) / (2 * p) + -(1 : ℝ) / (2 * q) + -(1 : ℝ) / (2 * r) =
              -(1 / 2) * (1 / p + 1 / q + 1 / r) := by ring
          rw [h2, hsum]; ring
        rw [hexp, Real.rpow_zero]
      have hf1 := youngConst_factor_eq hp
      have hf2 := youngConst_factor_eq hq
      have hf3 := youngConst_factor_eq hr
      dsimp only at hf1 hf2 hf3
      calc (4 * Real.pi) ^ (-(1 : ℝ) / (2 * p)) * a₁ ^ (-(1 : ℝ) / (2 * p)) *
            ((4 * Real.pi) ^ (-(1 : ℝ) / (2 * q)) * a₂ ^ (-(1 : ℝ) / (2 * q))) *
            ((4 * Real.pi) ^ (-(1 : ℝ) / (2 * r)) * a₃ ^ (-(1 : ℝ) / (2 * r))) *
            (4 * Real.pi * (Real.sqrt c₁ * Real.sqrt c₂ * Real.sqrt c₃))
          = ((4 * Real.pi) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi) ^ (-(1 : ℝ) / (2 * q)) *
              (4 * Real.pi) ^ (-(1 : ℝ) / (2 * r)) * (4 * Real.pi)) *
            ((a₁ ^ (-(1 : ℝ) / (2 * p)) * Real.sqrt c₁) *
              (a₂ ^ (-(1 : ℝ) / (2 * q)) * Real.sqrt c₂) *
              (a₃ ^ (-(1 : ℝ) / (2 * r)) * Real.sqrt c₃)) := by ring
        _ = youngConst p * youngConst q * youngConst r := by rw [hpi_cancel, one_mul, hf1, hf2, hf3]
    calc (4 * Real.pi * a₁) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi * a₂) ^ (-(1 : ℝ) / (2 * q)) *
          (4 * Real.pi * a₃) ^ (-(1 : ℝ) / (2 * r)) *
          (∫ w, Φ₁.φ w) ^ (1 / p) * (∫ w, Φ₂.φ w) ^ (1 / q) * (∫ w, Φ₃.φ w) ^ (1 / r) *
          (4 * Real.pi * Real.sqrt (c₁ * c₂ * c₃))
        = ((4 * Real.pi * a₁) ^ (-(1 : ℝ) / (2 * p)) * (4 * Real.pi * a₂) ^ (-(1 : ℝ) / (2 * q)) *
            (4 * Real.pi * a₃) ^ (-(1 : ℝ) / (2 * r)) * (4 * Real.pi * Real.sqrt (c₁ * c₂ * c₃))) *
          (∫ w, Φ₁.φ w) ^ (1 / p) * (∫ w, Φ₂.φ w) ^ (1 / q) * (∫ w, Φ₃.φ w) ^ (1 / r) := by ring
      _ = youngConst p * youngConst q * youngConst r *
          (∫ w, Φ₁.φ w) ^ (1 / p) * (∫ w, Φ₂.φ w) ^ (1 / q) * (∫ w, Φ₃.φ w) ^ (1 / r) := by rw [h4pi]
  rw [hlim_val] at hlim_rescaled
  refine hlim_rescaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hchange t ht).symm

/-- **1D Sharp Young inequality for `SmoothTestFn`:** -/
theorem sharp_young_1d_smooth (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2) :
    ∫ z : ℝ × ℝ, (Φ₁.φ z.1) ^ (1 / p) * (Φ₂.φ z.2) ^ (1 / q) * (Φ₃.φ (z.1 + z.2)) ^ (1 / r)
      ∂(volume.prod volume) ≤
      youngConst p * youngConst q * youngConst r *
      (∫ w : ℝ, Φ₁.φ w) ^ (1 / p) * (∫ w : ℝ, Φ₂.φ w) ^ (1 / q) * (∫ w : ℝ, Φ₃.φ w) ^ (1 / r) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set c₁ := 1 - 1 / p
  set c₂ := 1 - 1 / q
  set c₃ := 1 - 1 / r
  have ha₁ : 0 < c₁ / p := div_pos (by dsimp only [c₁]; rw [sub_pos, div_lt_one hp0]; exact hp) hp0
  have ha₂ : 0 < c₂ / q := div_pos (by dsimp only [c₂]; rw [sub_pos, div_lt_one hq0]; exact hq) hq0
  have ha₃ : 0 < c₃ / r := div_pos (by dsimp only [c₃]; rw [sub_pos, div_lt_one hr0]; exact hr) hr0
  set F := heatTrilinearProd Φ₁.φ Φ₂.φ Φ₃.φ p q r (c₁ / p) (c₂ / q) (c₃ / r)
  have hmono := monotoneOn_heatTrilinearProd Φ₁ Φ₂ Φ₃ hp hq hr hsum
  have hlim0 := tendsto_heatTrilinearProd_zero Φ₁ Φ₂ Φ₃ hp hq hr ha₁ ha₂ ha₃
  have hlimInf := tendsto_heatTrilinearProd_atTop Φ₁ Φ₂ Φ₃ hp hq hr hsum
  -- For every `t > 0`, `F(t) ≤ lim_{s → ∞} F(s)` and `lim_{t → 0⁺} F(t) ≤ F(1)`
  have hle_inf : ∀ t > 0, F t ≤ youngConst p * youngConst q * youngConst r *
      (∫ w : ℝ, Φ₁.φ w) ^ (1 / p) * (∫ w : ℝ, Φ₂.φ w) ^ (1 / q) * (∫ w : ℝ, Φ₃.φ w) ^ (1 / r) := fun t ht =>
    ge_of_tendsto hlimInf (by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hmono ht (lt_of_lt_of_le ht hs) hs)
  exact le_of_tendsto hlim0 (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hle_inf t ht)

/-! ### Part 6: Extension to All Nonnegative Measurable Functions and 1D Convolution Form -/

/-- **1D Sharp Young inequality for continuous compactly supported nonnegative functions `f, g, h`.** -/
theorem sharp_young_1d_cc {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2)
    {f g h : ℝ → ℝ}
    (hf_c : Continuous f) (hg_c : Continuous g) (hh_c : Continuous h)
    (hf_cs : HasCompactSupport f) (hg_cs : HasCompactSupport g) (hh_cs : HasCompactSupport h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) (hh_nn : ∀ z, 0 ≤ h z) :
    ∫ z : ℝ × ℝ, f z.1 * g z.2 * h (z.1 + z.2) ∂(volume.prod volume) ≤
      youngConst p * youngConst q * youngConst r *
      (∫ x : ℝ, f x ^ p) ^ (1 / p) * (∫ y : ℝ, g y ^ q) ^ (1 / q) * (∫ z : ℝ, h z ^ r) ^ (1 / r) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  -- Helper: build `SmoothTestFn` from `u^s` when `∫ u^s > 0`
  have mkTest : ∀ (u : ℝ → ℝ) (s : ℝ), 1 < s → Continuous u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
      0 < ∫ x : ℝ, u x ^ s → ∃ Φ : SmoothTestFn, Φ.φ = fun x => u x ^ s := by
    intro u s hs hu_c hu_cs hu_nn hint
    have hs0 : 0 < s := by linarith
    obtain ⟨R, hR_sub⟩ := (hu_cs.isBounded).subset_closedBall (0 : ℝ)
    set R' := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hcont_us : Continuous (fun x => u x ^ s) :=
      (Real.continuous_rpow_const hs0.le).comp hu_c
    have hcs_us : HasCompactSupport (fun x => u x ^ s) := hu_cs.mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by rw [h0, Real.zero_rpow hs0.ne'])
    obtain ⟨M, hM⟩ := hcs_us.exists_bound_of_continuous hcont_us
    refine ⟨⟨fun x => u x ^ s, hcont_us, fun x => Real.rpow_nonneg (hu_nn x) s,
      R', hR', fun x hx => ?_, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
      fun x => (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x).trans (le_max_left M 1)), hint⟩, rfl⟩
    have hnot : x ∉ tsupport u := by
      intro hm
      have h1 := hR_sub hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      have : |x| ≤ R' := h1.trans (le_max_left R 1)
      linarith
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [hu0, Real.zero_rpow hs0.ne']
  -- Handle zero-integral cases trivially
  have h_zero_case : ∀ (u : ℝ → ℝ) (s : ℝ), 1 < s → Continuous u → HasCompactSupport u →
      (∀ x, 0 ≤ u x) → ∫ x : ℝ, u x ^ s = 0 → ∀ x, u x = 0 := by
    intro u s hs hu_c hu_cs hu_nn h0 x
    have hs0 : 0 < s := by linarith
    have hcont_us : Continuous (fun y => u y ^ s) := (Real.continuous_rpow_const hs0.le).comp hu_c
    have hcs_us : HasCompactSupport (fun y => u y ^ s) := by
      refine hu_cs.mono ?_
      intro y hy
      rw [Function.mem_support] at hy ⊢
      intro h1; exact hy (by rw [h1, Real.zero_rpow hs0.ne'])
    have hae : (fun y => u y ^ s) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => Real.rpow_nonneg (hu_nn y) s)
        (hcont_us.integrable_of_hasCompactSupport hcs_us)).mp h0
    have heq : ∀ y, u y ^ s = 0 := fun y =>
      congrFun (Continuous.ae_eq_iff_eq volume hcont_us continuous_const |>.mp hae) y
    have := heq x
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hu_nn x) (Ne.symm hne)) s).ne' this
  have hf_int_nn : 0 ≤ ∫ x : ℝ, f x ^ p := integral_nonneg fun x => Real.rpow_nonneg (hf_nn x) p
  have hg_int_nn : 0 ≤ ∫ y : ℝ, g y ^ q := integral_nonneg fun y => Real.rpow_nonneg (hg_nn y) q
  have hh_int_nn : 0 ≤ ∫ z : ℝ, h z ^ r := integral_nonneg fun z => Real.rpow_nonneg (hh_nn z) r
  have hCp := (youngConst_pos hp).le
  have hCq := (youngConst_pos hq).le
  have hCr := (youngConst_pos hr).le
  by_cases hfp : ∫ x : ℝ, f x ^ p = 0
  · have hfz := h_zero_case f p hp hf_c hf_cs hf_nn hfp
    simp_rw [hfz, zero_mul, integral_zero]
    positivity
  by_cases hgq : ∫ y : ℝ, g y ^ q = 0
  · have hgz := h_zero_case g q hq hg_c hg_cs hg_nn hgq
    simp_rw [hgz, mul_zero, zero_mul, integral_zero]
    positivity
  by_cases hhr : ∫ z : ℝ, h z ^ r = 0
  · have hhz := h_zero_case h r hr hh_c hh_cs hh_nn hhr
    simp_rw [hhz, mul_zero, integral_zero]
    positivity
  obtain ⟨Φ₁, hΦ₁⟩ := mkTest f p hp hf_c hf_cs hf_nn (lt_of_le_of_ne hf_int_nn (Ne.symm hfp))
  obtain ⟨Φ₂, hΦ₂⟩ := mkTest g q hq hg_c hg_cs hg_nn (lt_of_le_of_ne hg_int_nn (Ne.symm hgq))
  obtain ⟨Φ₃, hΦ₃⟩ := mkTest h r hr hh_c hh_cs hh_nn (lt_of_le_of_ne hh_int_nn (Ne.symm hhr))
  have hmain := sharp_young_1d_smooth Φ₁ Φ₂ Φ₃ hp hq hr hsum
  rw [hΦ₁, hΦ₂, hΦ₃] at hmain
  have hpow_f : ∀ x, (f x ^ p) ^ (1 / p) = f x := fun x => by
    rw [← Real.rpow_mul (hf_nn x), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hpow_g : ∀ y, (g y ^ q) ^ (1 / q) = g y := fun y => by
    rw [← Real.rpow_mul (hg_nn y), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hpow_h : ∀ z, (h z ^ r) ^ (1 / r) = h z := fun z => by
    rw [← Real.rpow_mul (hh_nn z), mul_one_div_cancel hr0.ne', Real.rpow_one]
  simp_rw [hpow_f, hpow_g, hpow_h] at hmain
  exact hmain

set_option maxHeartbeats 800000 in
/-- **1D Sharp Young inequality (trilinear `ℝ≥0∞` form)** for ALL nonnegative measurable
functions `f, g, h : ℝ → ℝ≥0∞` with `1/p + 1/q + 1/r = 2`, `p, q, r > 1`. -/
theorem sharp_young_1d_ennreal {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2)
    {f g h : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hh : AEMeasurable h volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * h (x + y) ≤
      ENNReal.ofReal (youngConst p * youngConst q * youngConst r) *
      (∫⁻ x : ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : ℝ, g y ^ q) ^ (1 / q) *
      (∫⁻ z : ℝ, h z ^ r) ^ (1 / r) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set C := youngConst p * youngConst q * youngConst r
  have hC_pos : 0 < C := mul_pos (mul_pos (youngConst_pos hp) (youngConst_pos hq)) (youngConst_pos hr)
  -- Trivial cases when any norm is 0 or ⊤
  by_cases hf0 : ∫⁻ x : ℝ, f x ^ p = 0
  · have htriv := trilinear_young_1d_ennreal hp hq hr hsum hf hg hh
    rw [hf0, ENNReal.zero_rpow_of_pos (by positivity), zero_mul, zero_mul] at htriv
    exact htriv.trans (zero_le)
  by_cases hg0 : ∫⁻ y : ℝ, g y ^ q = 0
  · have htriv := trilinear_young_1d_ennreal hp hq hr hsum hf hg hh
    rw [hg0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero, zero_mul] at htriv
    exact htriv.trans (zero_le)
  by_cases hh0 : ∫⁻ z : ℝ, h z ^ r = 0
  · have htriv := trilinear_young_1d_ennreal hp hq hr hsum hf hg hh
    rw [hh0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero] at htriv
    exact htriv.trans (zero_le)
  have hpow_ne0 : ∀ {x s : ℝ≥0∞} {a : ℝ}, x ≠ 0 → 0 < a → x ^ a ≠ 0 := by
    intro x _ a hx ha
    by_cases hxt : x = ⊤
    · rw [hxt, ENNReal.top_rpow_of_pos ha]; exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hx) hxt).ne'
  by_cases hftop : ∫⁻ x : ℝ, f x ^ p = ⊤
  · rw [hftop, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne',
      ENNReal.top_mul (hpow_ne0 (s := 0) hg0 (by positivity)),
      ENNReal.top_mul (hpow_ne0 (s := 0) hh0 (by positivity))]
    exact le_top
  by_cases hgtop : ∫⁻ y : ℝ, g y ^ q = ⊤
  · rw [hgtop, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' (hpow_ne0 (s := 0) hf0 (by positivity))),
      ENNReal.top_mul (hpow_ne0 (s := 0) hh0 (by positivity))]
    exact le_top
  by_cases hhtop : ∫⁻ z : ℝ, h z ^ r = ⊤
  · rw [hhtop, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne'
        (hpow_ne0 (s := 0) hf0 (by positivity))) (hpow_ne0 (s := 0) hg0 (by positivity)))]
    exact le_top
  -- Now all three L^p, L^q, L^r norms are finite and positive!
  set A := (∫⁻ x : ℝ, f x ^ p) ^ (1 / p)
  set B := (∫⁻ y : ℝ, g y ^ q) ^ (1 / q)
  set D := (∫⁻ z : ℝ, h z ^ r) ^ (1 / r)
  have hA_ne : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hftop
  have hB_ne : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hgtop
  have hD_ne : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hhtop
  -- Helper: approximate `u : ℝ → ℝ≥0∞` in `L^s` by nonnegative `u_c ∈ C_c(ℝ)`
  have approx : ∀ (u : ℝ → ℝ≥0∞) (s : ℝ), 1 < s → AEMeasurable u volume → (∫⁻ x : ℝ, u x ^ s) ≠ ⊤ →
      ∀ ε : ℝ, 0 < ε → ∃ v : ℝ → ℝ, Continuous v ∧ HasCompactSupport v ∧ (∀ x, 0 ≤ v x) ∧
        (∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s) ^ (1 / s) ≤ ENNReal.ofReal ε ∧
        (∫⁻ x : ℝ, ENNReal.ofReal (v x) ^ s) ^ (1 / s) ≤ (∫⁻ x : ℝ, u x ^ s) ^ (1 / s) + ENNReal.ofReal ε := by
    intro u s hs hu htop ε hε
    have hs0 : 0 < s := by linarith
    have hu_fin : ∀ᵐ x ∂volume, u x ≠ ⊤ :=
      (ae_lt_top' (hu.pow_const s) htop).mono fun x hx hxt => by
        rw [hxt, ENNReal.top_rpow_of_pos hs0] at hx; exact hx.ne rfl
    have hmem : MemLp (fun x => (u x).toReal) (ENNReal.ofReal s) volume := by
      rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top]
      · unfold eLpNorm'
        rw [ENNReal.toReal_ofReal hs0.le]
        have heq : (fun x : ℝ => ‖(u x).toReal‖ₑ ^ s) =ᵐ[volume] fun x => u x ^ s := by
          filter_upwards [hu_fin] with x hx
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
        rw [lintegral_congr_ae heq]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) htop
      · exact hu.ennreal_toReal.aestronglyMeasurable
    obtain ⟨v0, hv0_cs, hv0_dist, hv0_c, hv0_mem⟩ :=
      hmem.exists_hasCompactSupport_integral_rpow_sub_le hs0 (Real.rpow_pos_of_pos hε s)
    -- Replace `v0` by `v = max v0 0` (still continuous, compactly supported, and closer to `u.toReal ≥ 0`!)
    set v : ℝ → ℝ := fun x => max (v0 x) 0
    have hv_c : Continuous v := hv0_c.max continuous_const
    have hv_cs : HasCompactSupport v := hv0_cs.mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by dsimp only [v]; rw [h0, max_self])
    have hv_nn : ∀ x, 0 ≤ v x := fun x => le_max_right _ _
    have hcloser : ∀ x, |(u x).toReal - v x| ≤ |(u x).toReal - v0 x| := fun x => by
      dsimp only [v]
      have hu0 : 0 ≤ (u x).toReal := ENNReal.toReal_nonneg
      by_cases h0 : 0 ≤ v0 x
      · rw [max_eq_left h0]
      · push Not at h0
        rw [max_eq_right h0.le, sub_zero, abs_of_nonneg hu0, abs_of_nonneg (by linarith)]
        linarith
    have hv_dist : (∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s) ^ (1 / s) ≤ ENNReal.ofReal ε := by
      have hint_sub : Integrable (fun x : ℝ => ‖(u x).toReal - v0 x‖ ^ s) volume :=
        (hmem.sub hv0_mem).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top |> fun h => by
          simpa [ENNReal.toReal_ofReal hs0.le] using h
      have hle_int : ∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s ≤ ENNReal.ofReal (ε ^ s) := by
        calc ∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (‖(u x).toReal - v0 x‖ ^ s) := by
              refine lintegral_mono fun x => ?_
              rw [Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hcloser x)) hs0.le
          _ = ENNReal.ofReal (∫ x : ℝ, ‖(u x).toReal - v0 x‖ ^ s) :=
              (ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall fun x => by positivity)).symm
          _ ≤ ENNReal.ofReal (ε ^ s) := ENNReal.ofReal_le_ofReal hv0_dist
      calc (∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s) ^ (1 / s)
          ≤ (ENNReal.ofReal (ε ^ s)) ^ (1 / s) := ENNReal.rpow_le_rpow hle_int (by positivity)
        _ = ENNReal.ofReal ((ε ^ s) ^ (1 / s)) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le s) (by positivity)
        _ = ENNReal.ofReal ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
    have hv_norm : (∫⁻ x : ℝ, ENNReal.ofReal (v x) ^ s) ^ (1 / s) ≤
        (∫⁻ x : ℝ, u x ^ s) ^ (1 / s) + ENNReal.ofReal ε := by
      -- Minkowski in `ℝ≥0∞`: `v(x) ≤ u(x).toReal + |u(x).toReal - v(x)|`
      have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (v x) ≤ u x + ENNReal.ofReal |(u x).toReal - v x| := by
        filter_upwards [hu_fin] with x hx
        have hle : v x ≤ (u x).toReal + |(u x).toReal - v x| := by
          linarith [neg_abs_le ((u x).toReal - v x)]
        calc ENNReal.ofReal (v x)
            ≤ ENNReal.ofReal ((u x).toReal + |(u x).toReal - v x|) := ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal ((u x).toReal) + ENNReal.ofReal |(u x).toReal - v x| :=
              ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)
          _ = u x + ENNReal.ofReal |(u x).toReal - v x| := by rw [ENNReal.ofReal_toReal hx]
      have hmd : AEMeasurable (fun x : ℝ => ENNReal.ofReal |(u x).toReal - v x|) volume :=
        ((hu.ennreal_toReal.sub hv_c.measurable.aemeasurable).norm).ennreal_ofReal |> fun h => by
          simpa [Real.norm_eq_abs] using h
      have htri := ENNReal.lintegral_Lp_add_le hu hmd hs.le
      calc (∫⁻ x : ℝ, ENNReal.ofReal (v x) ^ s) ^ (1 / s)
          ≤ (∫⁻ x : ℝ, (u x + ENNReal.ofReal |(u x).toReal - v x|) ^ s) ^ (1 / s) :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt.mono fun x hx => ENNReal.rpow_le_rpow hx hs0.le)) (by positivity)
        _ ≤ (∫⁻ x : ℝ, u x ^ s) ^ (1 / s) + (∫⁻ x : ℝ, ENNReal.ofReal |(u x).toReal - v x| ^ s) ^ (1 / s) := htri
        _ ≤ (∫⁻ x : ℝ, u x ^ s) ^ (1 / s) + ENNReal.ofReal ε := add_le_add_right hv_dist _
    exact ⟨v, hv_c, hv_cs, hv_nn, hv_dist, hv_norm⟩
  -- For any `ε > 0`, approximate `f, g, h` by `fc, gc, hc ∈ C_c` and pass `ε → 0`
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * h (x + y) ≤
      ENNReal.ofReal C * (A + ENNReal.ofReal ε) * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) +
      ENNReal.ofReal ε * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) +
      A * ENNReal.ofReal ε * (D + ENNReal.ofReal ε) +
      A * B * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨fc, hfc_c, hfc_cs, hfc_nn, hfc_d, hfc_n⟩ := approx f p hp hf hftop ε hε
    obtain ⟨gc, hgc_c, hgc_cs, hgc_nn, hgc_d, hgc_n⟩ := approx g q hq hg hgtop ε hε
    obtain ⟨hc, hhc_c, hhc_cs, hhc_nn, hhc_d, hhc_n⟩ := approx h r hr hh hhtop ε hε
    have hf_fin : ∀ᵐ x ∂volume, f x ≠ ⊤ :=
      (ae_lt_top' (hf.pow_const p) hftop).mono fun x hx hxt => by rw [hxt, ENNReal.top_rpow_of_pos hp0] at hx; exact hx.ne rfl
    have hg_fin : ∀ᵐ y ∂volume, g y ≠ ⊤ :=
      (ae_lt_top' (hg.pow_const q) hgtop).mono fun y hy hyt => by rw [hyt, ENNReal.top_rpow_of_pos hq0] at hy; exact hy.ne rfl
    have hh_fin : ∀ᵐ z ∂volume, h z ≠ ⊤ :=
      (ae_lt_top' (hh.pow_const r) hhtop).mono fun z hz hzt => by rw [hzt, ENNReal.top_rpow_of_pos hr0] at hz; exact hz.ne rfl
    -- Pointwise telescope: `f g h ≤ fc gc hc + |f - fc| gc hc + f |g - gc| hc + f g |h - hc|` a.e.
    set df : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal |(f x).toReal - fc x|
    set dg : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal |(g y).toReal - gc y|
    set dh : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |(h z).toReal - hc z|
    have hpt_f : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal (fc x) + df x := by
      filter_upwards [hf_fin] with x hx
      rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_add (hfc_nn x) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((f x).toReal - fc x)])
    have hpt_g : ∀ᵐ y ∂volume, g y ≤ ENNReal.ofReal (gc y) + dg y := by
      filter_upwards [hg_fin] with y hy
      rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_add (hgc_nn y) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((g y).toReal - gc y)])
    have hpt_h : ∀ᵐ z ∂volume, h z ≤ ENNReal.ofReal (hc z) + dh z := by
      filter_upwards [hh_fin] with z hz
      rw [← ENNReal.ofReal_toReal hz, ← ENNReal.ofReal_add (hhc_nn z) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((h z).toReal - hc z)])
    have hpt_prod : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
        f z.1 * g z.2 * h (z.1 + z.2) ≤
        ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
        df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
        f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) +
        f z.1 * g z.2 * dh (z.1 + z.2) := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hpt_f
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hpt_g
      have h3 := quasiMeasurePreserving_add_prod.ae hpt_h
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      calc f z.1 * g z.2 * h (z.1 + z.2)
          ≤ f z.1 * g z.2 * (ENNReal.ofReal (hc (z.1 + z.2)) + dh (z.1 + z.2)) := by gcongr
        _ = f z.1 * g z.2 * ENNReal.ofReal (hc (z.1 + z.2)) + f z.1 * g z.2 * dh (z.1 + z.2) := by ring
        _ ≤ f z.1 * (ENNReal.ofReal (gc z.2) + dg z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * g z.2 * dh (z.1 + z.2) := by gcongr
        _ = f z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * g z.2 * dh (z.1 + z.2) := by ring
        _ ≤ (ENNReal.ofReal (fc z.1) + df z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * g z.2 * dh (z.1 + z.2) := by gcongr
        _ = ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
            df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) +
            f z.1 * g z.2 * dh (z.1 + z.2) := by ring
    -- Integrate over `ℝ × ℝ` and bound each of the 4 terms
    have hqmp1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hqmp2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hmf : AEMeasurable (fun z : ℝ × ℝ => f z.1) (volume.prod volume) := hf.comp_quasiMeasurePreserving hqmp1
    have hmg : AEMeasurable (fun z : ℝ × ℝ => g z.2) (volume.prod volume) := hg.comp_quasiMeasurePreserving hqmp2
    have hmh : AEMeasurable (fun z : ℝ × ℝ => h (z.1 + z.2)) (volume.prod volume) := hh.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod
    have hmdf : AEMeasurable df volume :=
      (hf.ennreal_toReal.sub hfc_c.measurable.aemeasurable).norm.ennreal_ofReal |> fun h => by
        simpa [Real.norm_eq_abs] using h
    have hmdg : AEMeasurable dg volume :=
      (hg.ennreal_toReal.sub hgc_c.measurable.aemeasurable).norm.ennreal_ofReal |> fun h => by
        simpa [Real.norm_eq_abs] using h
    have hmdh : AEMeasurable dh volume :=
      (hh.ennreal_toReal.sub hhc_c.measurable.aemeasurable).norm.ennreal_ofReal |> fun h => by
        simpa [Real.norm_eq_abs] using h
    have hmfc : AEMeasurable (fun x => ENNReal.ofReal (fc x)) volume :=
      hfc_c.measurable.ennreal_ofReal.aemeasurable
    have hmgc : AEMeasurable (fun y => ENNReal.ofReal (gc y)) volume :=
      hgc_c.measurable.ennreal_ofReal.aemeasurable
    have hmhc : AEMeasurable (fun z => ENNReal.ofReal (hc z)) volume :=
      hhc_c.measurable.ennreal_ofReal.aemeasurable
    rw [← lintegral_prod (fun z : ℝ × ℝ => f z.1 * g z.2 * h (z.1 + z.2)) ((hmf.mul hmg).mul hmh)]
    have hmain_cc : ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume) ≤
        ENNReal.ofReal C * (A + ENNReal.ofReal ε) * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) := by
      have hcc := sharp_young_1d_cc hp hq hr hsum hfc_c hgc_c hhc_c hfc_cs hgc_cs hhc_cs hfc_nn hgc_nn hhc_nn
      have hint_cc : Integrable (fun z : ℝ × ℝ => fc z.1 * gc z.2 * hc (z.1 + z.2)) (volume.prod volume) := by
        have hcs : HasCompactSupport (fun z : ℝ × ℝ => fc z.1 * gc z.2 * hc (z.1 + z.2)) := by
          refine HasCompactSupport.of_support_subset_isCompact (hfc_cs.prod hgc_cs) ?_
          intro z hz
          rw [Function.mem_support] at hz
          have h1 : fc z.1 ≠ 0 := fun h0 => hz (by rw [h0, zero_mul, zero_mul])
          have h2 : gc z.2 ≠ 0 := fun h0 => hz (by rw [h0, mul_zero, zero_mul])
          exact ⟨subset_tsupport fc h1, subset_tsupport gc h2⟩
        exact (((hfc_c.comp continuous_fst).mul (hgc_c.comp continuous_snd)).mul
          (hhc_c.comp (continuous_fst.add continuous_snd))).integrable_of_hasCompactSupport hcs
      have hlhs : ∫⁻ z : ℝ × ℝ,
          ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume) =
          ENNReal.ofReal (∫ z : ℝ × ℝ, fc z.1 * gc z.2 * hc (z.1 + z.2) ∂(volume.prod volume)) := by
        have heq : (fun z : ℝ × ℝ => ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2))) =
            fun z => ENNReal.ofReal (fc z.1 * gc z.2 * hc (z.1 + z.2)) := by
          funext z
          rw [← ENNReal.ofReal_mul (hfc_nn z.1), ← ENNReal.ofReal_mul (mul_nonneg (hfc_nn z.1) (hgc_nn z.2))]
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_cc
          (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (hfc_nn z.1) (hgc_nn z.2)) (hhc_nn (z.1 + z.2)))]
      have hnorm_eq : ∀ (u : ℝ → ℝ) (s : ℝ), 1 < s → Continuous u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
          ENNReal.ofReal ((∫ x : ℝ, u x ^ s) ^ (1 / s)) = (∫⁻ x : ℝ, ENNReal.ofReal (u x) ^ s) ^ (1 / s) := by
        intro u s hs hu_c hu_cs hu_nn
        have hs0 : 0 < s := by linarith
        have hcont_us : Continuous (fun x => u x ^ s) := (Real.continuous_rpow_const hs0.le).comp hu_c
        have hcs_us : HasCompactSupport (fun x => u x ^ s) := hu_cs.mono fun x hx => by
          rw [Function.mem_support] at hx ⊢
          intro h0; exact hx (by rw [h0, Real.zero_rpow hs0.ne'])
        have hint_us : Integrable (fun x : ℝ => u x ^ s) volume :=
          hcont_us.integrable_of_hasCompactSupport hcs_us
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hu_nn x) s) (by positivity),
          ofReal_integral_eq_lintegral_ofReal hint_us (Eventually.of_forall fun x => Real.rpow_nonneg (hu_nn x) s)]
        congr 2; funext x; exact (ENNReal.ofReal_rpow_of_nonneg (hu_nn x) hs0.le).symm
      rw [hlhs]
      refine (ENNReal.ofReal_le_ofReal hcc).trans ?_
      have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (youngConst_pos hp).le (youngConst_pos hq).le) (youngConst_pos hr).le
      have hfp_nn : 0 ≤ (∫ x : ℝ, fc x ^ p) ^ (1 / p) := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hfc_nn x) p) _
      have hgq_nn : 0 ≤ (∫ x : ℝ, gc x ^ q) ^ (1 / q) := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hgc_nn x) q) _
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC_nn hfp_nn) hgq_nn),
        ENNReal.ofReal_mul (mul_nonneg hC_nn hfp_nn),
        ENNReal.ofReal_mul hC_nn,
        hnorm_eq fc p hp hfc_c hfc_cs hfc_nn,
        hnorm_eq gc q hq hgc_c hgc_cs hgc_nn,
        hnorm_eq hc r hr hhc_c hhc_cs hhc_nn]
      gcongr
    have hm1 : AEMeasurable (fun z : ℝ × ℝ =>
        df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)))
        (volume.prod volume) :=
      ((hmdf.comp_quasiMeasurePreserving hqmp1).mul (hmgc.comp_quasiMeasurePreserving hqmp2)).mul
        (hmhc.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod)
    have hm2 : AEMeasurable (fun z : ℝ × ℝ =>
        f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)))
        (volume.prod volume) :=
      (hmf.mul (hmdg.comp_quasiMeasurePreserving hqmp2)).mul
        (hmhc.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod)
    have hm3 : AEMeasurable (fun z : ℝ × ℝ =>
        f z.1 * g z.2 * dh (z.1 + z.2))
        (volume.prod volume) :=
      (hmf.mul hmg).mul (hmdh.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod)
    have herr1 : ∫⁻ z : ℝ × ℝ, df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume) ≤
        ENNReal.ofReal ε * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) := by
      rw [lintegral_prod _ hm1]
      exact (trilinear_young_1d_ennreal hp hq hr hsum hmdf hmgc hmhc).trans (by gcongr)
    have herr2 : ∫⁻ z : ℝ × ℝ, f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume) ≤
        A * ENNReal.ofReal ε * (D + ENNReal.ofReal ε) := by
      rw [lintegral_prod _ hm2]
      exact (trilinear_young_1d_ennreal hp hq hr hsum hf hmdg hmhc).trans (by gcongr)
    have herr3 : ∫⁻ z : ℝ × ℝ, f z.1 * g z.2 * dh (z.1 + z.2) ∂(volume.prod volume) ≤
        A * B * ENNReal.ofReal ε := by
      rw [lintegral_prod _ hm3]
      exact (trilinear_young_1d_ennreal hp hq hr hsum hf hg hmdh).trans (by gcongr)
    have hstep := lintegral_mono_ae hpt_prod
    have hsplit_int : ∫⁻ z : ℝ × ℝ,
        (ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
          df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) +
          f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) +
          f z.1 * g z.2 * dh (z.1 + z.2)) ∂(volume.prod volume) =
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (fc z.1) * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume)) +
        (∫⁻ z : ℝ × ℝ, df z.1 * ENNReal.ofReal (gc z.2) * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume)) +
        (∫⁻ z : ℝ × ℝ, f z.1 * dg z.2 * ENNReal.ofReal (hc (z.1 + z.2)) ∂(volume.prod volume)) +
        (∫⁻ z : ℝ × ℝ, f z.1 * g z.2 * dh (z.1 + z.2) ∂(volume.prod volume)) := by
      rw [lintegral_add_right' _ hm3, lintegral_add_right' _ hm2, lintegral_add_right' _ hm1]
    rw [hsplit_int] at hstep
    exact hstep.trans (add_le_add (add_le_add (add_le_add hmain_cc herr1) herr2) herr3)
  -- Take `ε → 0⁺` in `ℝ≥0∞`
  have hlim : Tendsto (fun ε : ℝ =>
      ENNReal.ofReal C * (A + ENNReal.ofReal ε) * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) +
      ENNReal.ofReal ε * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε) +
      A * ENNReal.ofReal ε * (D + ENNReal.ofReal ε) +
      A * B * ENNReal.ofReal ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal C * A * B * D)) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hA' : Tendsto (fun ε : ℝ => A + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 A) := by
      simpa using tendsto_const_nhds.add h0
    have hB' : Tendsto (fun ε : ℝ => B + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 B) := by
      simpa using tendsto_const_nhds.add h0
    have hD' : Tendsto (fun ε : ℝ => D + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 D) := by
      simpa using tendsto_const_nhds.add h0
    have h1a : Tendsto (fun ε : ℝ => ENNReal.ofReal C * (A + ENNReal.ofReal ε))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal C * A)) :=
      ENNReal.Tendsto.const_mul hA' (Or.inr ENNReal.ofReal_ne_top)
    have h1b := ENNReal.Tendsto.mul h1a (Or.inr hB_ne) hB' (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne))
    have h1 := ENNReal.Tendsto.mul h1b (Or.inr hD_ne) hD'
      (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne) hB_ne))
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * (B + ENNReal.ofReal ε) * (D + ENNReal.ofReal ε))
        (𝓝[>] 0) (𝓝 0) := by
      have h2a := ENNReal.Tendsto.mul h0 (Or.inr hB_ne) hB' (Or.inr ENNReal.zero_ne_top)
      rw [zero_mul] at h2a
      have h2b := ENNReal.Tendsto.mul h2a (Or.inr hD_ne) hD' (Or.inr ENNReal.zero_ne_top)
      simpa using h2b
    have h3 : Tendsto (fun ε : ℝ => A * ENNReal.ofReal ε * (D + ENNReal.ofReal ε))
        (𝓝[>] 0) (𝓝 0) := by
      have h3a : Tendsto (fun ε : ℝ => A * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (A * 0)) :=
        ENNReal.Tendsto.const_mul h0 (Or.inr hA_ne)
      rw [mul_zero] at h3a
      have h3b := ENNReal.Tendsto.mul h3a (Or.inr hD_ne) hD' (Or.inr ENNReal.zero_ne_top)
      simpa using h3b
    have h4 : Tendsto (fun ε : ℝ => A * B * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h4a : Tendsto (fun ε : ℝ => A * B * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (A * B * 0)) :=
        ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top hA_ne hB_ne))
      simpa using h4a
    simpa using ((h1.add h2).add h3).add h4
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hle_eps ε hε)

/-- **1D Sharp Young Convolution Inequality (`ℝ≥0∞` operator-norm form):**
For `1 < p, q, α` with `1/p + 1/q = 1 + 1/α` and nonnegative measurable `f, g : ℝ → ℝ≥0∞`,
```
  (∫⁻ z, (∫⁻ y, f y * g (z - y)) ^ α) ^ (1 / α)
    ≤ (C_p C_q / C_α) * (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q).
``` -/
theorem sharp_young_1d_conv {p q α : ℝ} (hp : 1 < p) (hq : 1 < q) (hα : 1 < α)
    (hsum : 1 / p + 1 / q = 1 + 1 / α)
    {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    (∫⁻ z : ℝ, (∫⁻ y : ℝ, f y * g (z - y)) ^ α) ^ (1 / α) ≤
      ENNReal.ofReal (youngConst p * youngConst q / youngConst α) *
      (∫⁻ x : ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : ℝ, g y ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hα0 : 0 < α := by linarith
  set r := α / (α - 1)
  have hr : 1 < r := by dsimp only [r]; rw [one_lt_div (by linarith)]; linarith
  have hr0 : 0 < r := by linarith
  have h1r : 1 / r = 1 - 1 / α := by dsimp only [r]; field_simp [hα0.ne', (by linarith : α - 1 ≠ 0)]
  have hsum3 : 1 / p + 1 / q + 1 / r = 2 := by linarith
  have hC_eq : youngConst p * youngConst q / youngConst α = youngConst p * youngConst q * youngConst r := by
    rw [youngConst_conj hα, div_eq_mul_inv, mul_assoc]
  rw [hC_eq]
  set F : ℝ → ℝ≥0∞ := fun z => ∫⁻ y : ℝ, f y * g (z - y)
  have hmp_sub_left : ∀ x : ℝ, MeasurePreserving (fun y : ℝ => x - y) volume volume := fun x => by
    have h1 := (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg (volume : Measure ℝ))
    simpa [Function.comp_def, sub_eq_add_neg] using h1
  have hqmp_sub : QuasiMeasurePreserving (fun w : ℝ × ℝ => w.1 - w.2) (volume.prod volume) volume := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun w : ℝ × ℝ => w.1 - w.2) ⁻¹' s)) = 0 := fun x => by
      have hpre : Prod.mk x ⁻¹' ((fun w : ℝ × ℝ => w.1 - w.2) ⁻¹' s) = (fun y : ℝ => x - y) ⁻¹' s := rfl
      rw [hpre, (hmp_sub_left x).measure_preimage hs.nullMeasurableSet, hs0]
    simp [hslice]
  have hF_meas : AEMeasurable F volume := by
    have h1 : AEMeasurable (fun w : ℝ × ℝ => f w.2 * g (w.1 - w.2)) (volume.prod volume) :=
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (hg.comp_quasiMeasurePreserving hqmp_sub)
    exact h1.lintegral_prod_right'
  -- Duality via `h_n(z) = min(F(z), n)^(α - 1) * 1_{[-n, n]}(z)` (whose L^r norm is finite!)
  have hduality : ∀ n : ℕ,
      (∫⁻ z in Icc (-(n : ℝ)) n, min (F z) n ^ α) ^ (1 / α) ≤
        ENNReal.ofReal (youngConst p * youngConst q * youngConst r) *
        (∫⁻ x : ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : ℝ, g y ^ q) ^ (1 / q) := fun n => by
    set Fn : ℝ → ℝ≥0∞ := Set.indicator (Icc (-(n : ℝ)) n) (fun z => min (F z) n)
    set hn : ℝ → ℝ≥0∞ := fun z => Fn z ^ (α - 1)
    have hFn_meas : AEMeasurable Fn volume :=
      (hF_meas.min aemeasurable_const).indicator measurableSet_Icc
    have hhn_meas : AEMeasurable hn volume := hFn_meas.pow_const (α - 1)
    have hFn_pow : ∀ z, Fn z ^ α = Fn z * hn z := fun z => by
      dsimp only [hn]
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
    have hhn_pow : ∀ z, hn z ^ r = Fn z ^ α := fun z => by
      dsimp only [hn, r]
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ α (by linarith : α - 1 ≠ 0)]
    have hIn_lt : ∫⁻ z : ℝ, Fn z ^ α < ⊤ := by
      have hle : ∀ z : ℝ, Fn z ^ α ≤ Set.indicator (Icc (-(n : ℝ)) n) (fun _ => ((n : ℝ≥0∞) ^ α)) z := fun z => by
        by_cases hz : z ∈ Icc (-(n : ℝ)) n
        · simp only [Fn, Set.indicator_of_mem hz]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hα0.le
        · simp only [Fn, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hα0, le_rfl]
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα0.le (ENNReal.natCast_ne_top n))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hIn_eq : ∫⁻ z in Icc (-(n : ℝ)) n, min (F z) n ^ α = ∫⁻ z : ℝ, Fn z ^ α := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; funext z
      by_cases hz : z ∈ Icc (-(n : ℝ)) n
      · simp [Fn, Set.indicator_of_mem hz]
      · simp [Fn, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hα0]
    rw [hIn_eq]
    by_cases hIn0 : ∫⁻ z : ℝ, Fn z ^ α = 0
    · rw [hIn0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    -- Bound `∫⁻ Fn^α ≤ ∫⁻ F * hn = ∫⁻ x, ∫⁻ y, f x * g y * hn (x + y)`
    have hstep1 : ∫⁻ z : ℝ, Fn z ^ α ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * hn (x + y) := by
      have h1 : ∫⁻ z : ℝ, Fn z ^ α ≤ ∫⁻ z : ℝ, F z * hn z := by
        refine lintegral_mono fun z => ?_
        rw [hFn_pow z]
        refine mul_le_mul_left ?_ _
        by_cases hz : z ∈ Icc (-(n : ℝ)) n
        · simp only [Fn, Set.indicator_of_mem hz]; exact min_le_left _ _
        · simp only [Fn, Set.indicator_of_notMem hz]; exact zero_le
      refine h1.trans_eq ?_
      -- Change variables `z = x + y` via Fubini + translation invariance
      have hm_sub : AEMeasurable (fun w : ℝ × ℝ => f w.2 * g (w.1 - w.2) * hn w.1) (volume.prod volume) :=
        ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          (hg.comp_quasiMeasurePreserving hqmp_sub)).mul
          (hhn_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      have hpull : ∀ z : ℝ, F z * hn z = ∫⁻ x : ℝ, f x * g (z - x) * hn z := fun z => by
        dsimp only [F]
        have hm_fg : AEMeasurable (fun y : ℝ => f y * g (z - y)) volume :=
          hf.mul (hg.comp_quasiMeasurePreserving (hmp_sub_left z).quasiMeasurePreserving)
        exact (lintegral_mul_const'' (hn z) hm_fg).symm
      simp_rw [hpull]
      rw [← lintegral_prod _ hm_sub, lintegral_prod_symm _ hm_sub]
      congr 1; funext x
      have htr := lintegral_add_left_eq_self (μ := volume) (fun z => f x * g (z - x) * hn z) x
      simpa [add_sub_cancel_left] using htr.symm
    have hsy := hstep1.trans (sharp_young_1d_ennreal hp hq hr hsum3 hf hg hhn_meas)
    simp_rw [hhn_pow] at hsy
    -- Divide both sides by `(∫⁻ Fn^α)^(1/r)`!
    set S := ∫⁻ z : ℝ, Fn z ^ α
    have hS_pos : 0 < S := pos_iff_ne_zero.mpr hIn0
    have hS_ne_top : S ≠ ⊤ := hIn_lt.ne
    have hS_split : S = S ^ (1 / α) * S ^ (1 / r) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), h1r]
      have : 1 / α + (1 - 1 / α) = 1 := by ring
      rw [this, ENNReal.rpow_one]
    have hSr_pos : S ^ (1 / r) ≠ 0 := (ENNReal.rpow_pos hS_pos hS_ne_top).ne'
    have hSr_top : S ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_ne_top
    conv_lhs at hsy => rw [hS_split]
    exact (ENNReal.mul_le_mul_iff_left hSr_pos hSr_top).mp hsy
  -- Pass `n → ∞` via monotone convergence!
  have hmono_int : Tendsto (fun n : ℕ => ∫⁻ z in Icc (-(n : ℝ)) n, min (F z) n ^ α) atTop
      (𝓝 (∫⁻ z : ℝ, F z ^ α)) := by
    have heq : ∀ n : ℕ, ∫⁻ z in Icc (-(n : ℝ)) n, min (F z) n ^ α =
        ∫⁻ z : ℝ, Set.indicator (Icc (-(n : ℝ)) n) (fun w => min (F w) n ^ α) z := fun n =>
      (lintegral_indicator measurableSet_Icc _).symm
    simp_rw [heq]
    have hlim_pt : ∀ z : ℝ, Tendsto (fun n : ℕ =>
        Set.indicator (Icc (-(n : ℝ)) n) (fun w => min (F w) n ^ α) z) atTop (𝓝 (F z ^ α)) := fun z => by
      obtain ⟨N, hN⟩ := exists_nat_gt |z|
      have hmin : Tendsto (fun n : ℕ => min (F z) (n : ℝ≥0∞)) atTop (𝓝 (F z)) := by
        simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      have hrpow := (ENNReal.continuous_rpow_const (y := α)).continuousAt.tendsto.comp hmin
      refine hrpow.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz : z ∈ Icc (-(n : ℝ)) n := by
        have h1 : |z| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      simp [Set.indicator_of_mem hz]
    have hmon : Monotone (fun n : ℕ => fun z : ℝ =>
        Set.indicator (Icc (-(n : ℝ)) n) (fun w => min (F w) n ^ α) z) := by
      intro m n hmn z
      by_cases hm : z ∈ Icc (-(m : ℝ)) m
      · have hn : z ∈ Icc (-(n : ℝ)) n :=
          ⟨by linarith [hm.1, (Nat.cast_le (α := ℝ)).mpr hmn],
           by linarith [hm.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        exact ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.mpr hmn)) hα0.le
      · simp only [Set.indicator_of_notMem hm]; exact zero_le
    have hm_n : ∀ n : ℕ, AEMeasurable (fun z : ℝ =>
        Set.indicator (Icc (-(n : ℝ)) n) (fun w => min (F w) n ^ α) z) volume := fun n =>
      ((hF_meas.min aemeasurable_const).pow_const α).indicator measurableSet_Icc
    have hiSup_int : ⨆ n : ℕ, ∫⁻ z : ℝ, Set.indicator (Icc (-(n : ℝ)) n) (fun w => min (F w) n ^ α) z =
        ∫⁻ z : ℝ, F z ^ α := by
      rw [← lintegral_iSup' hm_n (Eventually.of_forall fun z => fun m n hmn => hmon hmn z)]
      congr 1; funext z
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn => hmon hmn z) (hlim_pt z)
    rw [← hiSup_int]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmon hmn)
  have hrpow_lim := (ENNReal.continuous_rpow_const (y := 1 / α)).continuousAt.tendsto.comp hmono_int
  exact le_of_tendsto hrpow_lim (Eventually.of_forall hduality)

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
