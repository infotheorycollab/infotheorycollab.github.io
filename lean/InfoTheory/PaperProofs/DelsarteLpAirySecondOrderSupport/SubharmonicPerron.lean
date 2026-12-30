import Mathlib

/-!
# Subharmonic Functions, Binary Obstacle Perron Envelope, and Strip Monotonicity

Formalizes:
- Global subharmonicity `IsSubharmonic (u : ℂ → ℝ)` via upper semicontinuity and
  `Real.circleAverage`.
- Equivalence with local subharmonicity (`isSubharmonic_of_local`) via the maximum principle
  for locally subharmonic functions, Fourier trigonometric approximation on `AddCircle (2π)`,
  and upper-semicontinuous monotone approximation.
- The binary obstacle function `obstacle r z = min |Re z| (r + log (max ‖cosh z‖ ‖sinh z‖))`
  (eq. (6) of the manuscript) and its Perron envelope `perronEnvelope r z` (eq. (7)).
- Finiteness, subharmonicity of `perronEnvelope r`, vertical Lipschitz stability
  `|V_{r_1} - V_{r_2}| ≤ |r_1 - r_2|`, and the entire-function bound
  `‖H z‖ ≤ exp(n * O_r z) → ‖H z‖ ≤ exp(n * V_r z)`.
- **Theorem 2(c)** (`perronEnvelope_strip_monotonicity`): for every `r : ℝ` and `x : ℝ`,
  `y ↦ V_r (x + y * I)` is even, `π/2`-periodic, and nonincreasing on `[0, π/4]`, proved
  unconditionally by polarization.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open MeasureTheory Complex Real Filter Topology

/-- Real-valued subharmonic function on `ℂ`: upper semicontinuous and satisfying the
circle sub-mean-value inequality at every center and every positive radius. -/
def IsSubharmonic (u : ℂ → ℝ) : Prop :=
  UpperSemicontinuous u ∧
  ∀ z : ℂ, ∀ r : ℝ, 0 < r →
    CircleIntegrable u z r ∧ u z ≤ Real.circleAverage u z r

/-- Binary obstacle function `O_r(z) = min(|Re z|, r + log max(|cosh z|, |sinh z|))` (eq. (6)). -/
noncomputable def obstacle (r : ℝ) (z : ℂ) : ℝ :=
  min |z.re| (r + Real.log (max ‖Complex.cosh z‖ ‖Complex.sinh z‖))

/-- Perron envelope `V_r(z) = sup { u(z) | u subharmonic on ℂ, u ≤ O_r }` (eq. (7)). -/
noncomputable def perronEnvelope (r : ℝ) (z : ℂ) : ℝ :=
  sSup { v : ℝ | ∃ u : ℂ → ℝ, IsSubharmonic u ∧ (∀ w, u w ≤ obstacle r w) ∧ u z = v }

lemma isSubharmonic_const (c : ℝ) : IsSubharmonic (fun _ => c) := by
  refine ⟨upperSemicontinuous_const, fun z r _ => ?_⟩
  refine ⟨circleIntegrable_const c z r, ?_⟩
  rw [Real.circleAverage_const]

lemma upperSemicontinuous_max {u v : ℂ → ℝ} (hu : UpperSemicontinuous u)
    (hv : UpperSemicontinuous v) : UpperSemicontinuous (fun z => max (u z) (v z)) := by
  intro z b hb
  filter_upwards [hu z b (lt_of_le_of_lt (le_max_left _ _) hb),
    hv z b (lt_of_le_of_lt (le_max_right _ _) hb)] with w h1 h2
  exact max_lt h1 h2

lemma upperSemicontinuous_comp {u : ℂ → ℝ} (hu : UpperSemicontinuous u)
    {f : ℂ → ℂ} (hf : Continuous f) : UpperSemicontinuous (fun z => u (f z)) :=
  fun z b hb => (hf.continuousAt (x := z)).eventually (hu (f z) b hb)

lemma circleIntegrable_max {u v : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hu : CircleIntegrable u z r) (hv : CircleIntegrable v z r) :
    CircleIntegrable (fun w => max (u w) (v w)) z r :=
  ⟨hu.1.sup hv.1, hu.2.sup hv.2⟩

lemma circleAverage_mono_le {u v : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hu : CircleIntegrable u z r) (hv : CircleIntegrable v z r)
    (hle : ∀ w ∈ Metric.sphere z |r|, u w ≤ v w) :
    Real.circleAverage u z r ≤ Real.circleAverage v z r := by
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by positivity) hu hv fun θ _ =>
      hle _ (circleMap_mem_sphere' z r θ)) (by positivity)

lemma circleAverage_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    Real.circleAverage (fun w => c * u w) z r = c * Real.circleAverage u z r := by
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

lemma isSubharmonic_add_const {u : ℂ → ℝ} (hu : IsSubharmonic u) (c : ℝ) :
    IsSubharmonic (fun z => u z + c) := by
  refine ⟨hu.1.add upperSemicontinuous_const, fun z r hr => ?_⟩
  obtain ⟨hint, hle⟩ := hu.2 z r hr
  refine ⟨hint.add (circleIntegrable_const c z r), ?_⟩
  rw [show Real.circleAverage (fun z => u z + c) z r =
      Real.circleAverage u z r + Real.circleAverage (fun _ => c) z r from
    Real.circleAverage_add hint (circleIntegrable_const c z r), Real.circleAverage_const]
  linarith

lemma isSubharmonic_max {u v : ℂ → ℝ} (hu : IsSubharmonic u) (hv : IsSubharmonic v) :
    IsSubharmonic (fun z => max (u z) (v z)) := by
  refine ⟨upperSemicontinuous_max hu.1 hv.1, fun z r hr => ?_⟩
  obtain ⟨hint₁, hle₁⟩ := hu.2 z r hr
  obtain ⟨hint₂, hle₂⟩ := hv.2 z r hr
  have hint : CircleIntegrable (fun w => max (u w) (v w)) z r := circleIntegrable_max hint₁ hint₂
  refine ⟨hint, ?_⟩
  apply max_le
  · exact le_trans hle₁ (circleAverage_mono_le hint₁ hint fun w _ => le_max_left _ _)
  · exact le_trans hle₂ (circleAverage_mono_le hint₂ hint fun w _ => le_max_right _ _)

lemma isSubharmonic_translate {u : ℂ → ℝ} (hu : IsSubharmonic u) (c : ℂ) :
    IsSubharmonic (fun z => u (z + c)) := by
  refine ⟨upperSemicontinuous_comp hu.1 (continuous_id.add continuous_const), fun z r hr => ?_⟩
  obtain ⟨hint, hle⟩ := hu.2 (z + c) r hr
  have heq : (fun θ : ℝ => u (circleMap z r θ + c)) = (fun θ : ℝ => u (circleMap (z + c) r θ)) := by
    ext θ; simp [circleMap]; ring_nf
  refine ⟨?_, ?_⟩
  · simpa [CircleIntegrable, heq] using hint
  · simpa [Real.circleAverage_def, heq] using hle

lemma circleAverage_conj (u : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    Real.circleAverage (fun w => u (starRingEnd ℂ w)) z r =
      Real.circleAverage u (starRingEnd ℂ z) r := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  have hsubst :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u (starRingEnd ℂ (circleMap z r θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u (circleMap (starRingEnd ℂ z) r (2 * Real.pi - θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    simp only [circleMap, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    congr 2
    have hper : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      have : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
          (-(θ : ℂ)) * Complex.I + (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper]
    congr 1
    ring
  rw [hsubst]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => u (circleMap (starRingEnd ℂ z) r θ)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)

lemma isSubharmonic_conj {u : ℂ → ℝ} (hu : IsSubharmonic u) :
    IsSubharmonic (fun z => u (starRingEnd ℂ z)) := by
  refine ⟨upperSemicontinuous_comp hu.1 Complex.continuous_conj, fun z r hr => ?_⟩
  obtain ⟨hint, hle⟩ := hu.2 (starRingEnd ℂ z) r hr
  refine ⟨?_, ?_⟩
  · have hcomp : IntervalIntegrable (fun θ : ℝ => u (circleMap (starRingEnd ℂ z) r (2 * Real.pi - θ)))
        volume 0 (2 * Real.pi) := by
      have h := hint.comp_sub_left (2 * Real.pi)
      simpa using h.symm
    refine hcomp.congr fun θ _ => ?_
    congr 1
    simp only [circleMap, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    congr 2
    have hper : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      have : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
          (-(θ : ℂ)) * Complex.I + (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper]
    congr 1
    ring
  · rw [circleAverage_conj]
    exact hle

/-! ### Explicit trigonometric formula for the binary obstacle `O_r(x + iy)` -/

lemma norm_cosh_sq (x y : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = (Real.cosh (2 * x) + Real.cos (2 * y)) / 2 := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
    mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_one]
  have hch : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  have hcs : Real.cos (2 * y) = Real.cos y ^ 2 - Real.sin y ^ 2 := by
    rw [two_mul, Real.cos_add]; ring
  have h1 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have h2 : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  nlinarith

lemma norm_sinh_sq (x y : ℝ) :
    ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = (Real.cosh (2 * x) - Real.cos (2 * y)) / 2 := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
    mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_one]
  have hch : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  have hcs : Real.cos (2 * y) = Real.cos y ^ 2 - Real.sin y ^ 2 := by
    rw [two_mul, Real.cos_add]; ring
  have h1 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have h2 : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  nlinarith

lemma max_norm_cosh_sinh_sq (x y : ℝ) :
    max ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      (Real.cosh (2 * x) + |Real.cos (2 * y)|) / 2 := by
  have h1 := norm_cosh_sq x y
  have h2 := norm_sinh_sq x y
  have hmax : (max ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖) ^ 2 =
      max (‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
        (‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
    rcases le_total ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ with h | h
    · rw [max_eq_right h, max_eq_right (sq_le_sq' (by linarith [norm_nonneg (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I))]) h)]
    · rw [max_eq_left h, max_eq_left (sq_le_sq' (by linarith [norm_nonneg (Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))]) h)]
  rw [hmax, h1, h2]
  rcases le_total 0 (Real.cos (2 * y)) with hc | hc
  · rw [abs_of_nonneg hc, max_eq_left (by linarith)]
  · rw [abs_of_nonpos hc, max_eq_right (by linarith)]; ring

lemma max_norm_cosh_sinh_ge (z : ℂ) :
    (Real.sqrt 2)⁻¹ ≤ max ‖Complex.cosh z‖ ‖Complex.sinh z‖ := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hz]
  have hsq := max_norm_cosh_sinh_sq z.re z.im
  have hch : 1 ≤ Real.cosh (2 * z.re) := Real.one_le_cosh _
  have habs : 0 ≤ |Real.cos (2 * z.im)| := abs_nonneg _
  have hge : (1 : ℝ) / 2 ≤ (max ‖Complex.cosh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      ‖Complex.sinh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖) ^ 2 := by linarith
  have hnn : 0 ≤ max ‖Complex.cosh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      ‖Complex.sinh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ := le_max_of_le_left (norm_nonneg _)
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  nlinarith [sq_nonneg (max ‖Complex.cosh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      ‖Complex.sinh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ - (Real.sqrt 2)⁻¹),
    Real.sqrt_nonneg 2]

lemma obstacle_eq_trig (r x y : ℝ) :
    obstacle r ((x : ℂ) + (y : ℂ) * Complex.I) =
      min |x| (r + (1 / 2 : ℝ) * Real.log ((Real.cosh (2 * x) + |Real.cos (2 * y)|) / 2)) := by
  unfold obstacle
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  rw [hre]
  congr 2
  have hpos : 0 < max ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le (by positivity) (max_norm_cosh_sinh_ge _)
  have hlog : Real.log ((max ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖) ^ 2) =
      2 * Real.log (max ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖) := by
    rw [Real.log_pow]; ring
  rw [← max_norm_cosh_sinh_sq x y, hlog]
  ring

lemma obstacle_ge_const (r : ℝ) (z : ℂ) :
    min 0 (r - (1 / 2 : ℝ) * Real.log 2) ≤ obstacle r z := by
  unfold obstacle
  apply min_le_min
  · exact abs_nonneg _
  · have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    have hlog : Real.log ((Real.sqrt 2)⁻¹) ≤ Real.log (max ‖Complex.cosh z‖ ‖Complex.sinh z‖) :=
      Real.log_le_log hpos (max_norm_cosh_sinh_ge z)
    have hval : Real.log ((Real.sqrt 2)⁻¹) = -(1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith

lemma obstacle_continuous (r : ℝ) : Continuous (obstacle r) := by
  unfold obstacle
  refine Continuous.min (continuous_abs.comp Complex.continuous_re) ?_
  refine continuous_const.add ?_
  refine Continuous.log ?_ (fun z => (lt_of_lt_of_le (by positivity) (max_norm_cosh_sinh_ge z)).ne')
  exact (Complex.continuous_cosh.norm).max (Complex.continuous_sinh.norm)

lemma obstacle_even_y (r x y : ℝ) :
    obstacle r ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      obstacle r ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [obstacle_eq_trig, obstacle_eq_trig]
  simp [Real.cos_neg]

lemma obstacle_periodic_y (r x y : ℝ) :
    obstacle r ((x : ℂ) + ((y + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      obstacle r ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [obstacle_eq_trig, obstacle_eq_trig]
  have hcos : Real.cos (2 * (y + Real.pi / 2)) = -Real.cos (2 * y) := by
    have : 2 * (y + Real.pi / 2) = 2 * y + Real.pi := by ring
    rw [this, Real.cos_add_pi]
  rw [hcos, abs_neg]

lemma obstacle_polar_ineq (r x y₀ t : ℝ) (hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4))
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    obstacle r ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) ≤
      obstacle r ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) := by
  have habs : |Real.cos (2 * (y₀ + t))| ≤ |Real.cos (2 * (y₀ - t))| := by
    have hsq : Real.cos (2 * (y₀ + t)) ^ 2 ≤ Real.cos (2 * (y₀ - t)) ^ 2 := by
      have hdiff : Real.cos (2 * (y₀ - t)) ^ 2 - Real.cos (2 * (y₀ + t)) ^ 2 =
          Real.sin (4 * y₀) * Real.sin (4 * t) := by
        have h1 : Real.cos (2 * (y₀ - t)) ^ 2 = (1 + Real.cos (4 * y₀ - 4 * t)) / 2 := by
          have := Real.cos_two_mul (2 * (y₀ - t))
          have heq : 2 * (2 * (y₀ - t)) = 4 * y₀ - 4 * t := by ring
          rw [heq] at this; linarith
        have h2 : Real.cos (2 * (y₀ + t)) ^ 2 = (1 + Real.cos (4 * y₀ + 4 * t)) / 2 := by
          have := Real.cos_two_mul (2 * (y₀ + t))
          have heq : 2 * (2 * (y₀ + t)) = 4 * y₀ + 4 * t := by ring
          rw [heq] at this; linarith
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      have hs1 : 0 ≤ Real.sin (4 * y₀) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy₀.1]) (by linarith [hy₀.2])
      have hs2 : 0 ≤ Real.sin (4 * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith
    exact sq_le_sq.mp hsq
  have hpos : 0 < (Real.cosh (2 * x) + |Real.cos (2 * (y₀ + t))|) / 2 := by
    have := Real.one_le_cosh (2 * x)
    have := abs_nonneg (Real.cos (2 * (y₀ + t)))
    linarith
  have hlog : Real.log ((Real.cosh (2 * x) + |Real.cos (2 * (y₀ + t))|) / 2) ≤
      Real.log ((Real.cosh (2 * x) + |Real.cos (2 * (y₀ - t))|) / 2) :=
    Real.log_le_log hpos (by linarith)
  rw [obstacle_eq_trig, obstacle_eq_trig]
  exact min_le_min le_rfl (by linarith)

/-! ### Properties of the Perron envelope `V_r` -/

lemma perronEnvelope_le_obstacle (r : ℝ) (z : ℂ) : perronEnvelope r z ≤ obstacle r z := by
  unfold perronEnvelope
  apply csSup_le
  · exact ⟨min 0 (r - (1 / 2 : ℝ) * Real.log 2), fun _ => min 0 (r - (1 / 2 : ℝ) * Real.log 2),
      isSubharmonic_const _, fun w => obstacle_ge_const r w, rfl⟩
  · rintro _ ⟨u, _, hle, rfl⟩
    exact hle z

lemma le_perronEnvelope {r : ℝ} {u : ℂ → ℝ} (hu : IsSubharmonic u)
    (hle : ∀ w, u w ≤ obstacle r w) (z : ℂ) : u z ≤ perronEnvelope r z := by
  unfold perronEnvelope
  apply le_csSup
  · refine ⟨obstacle r z, ?_⟩
    rintro _ ⟨v, _, hv, rfl⟩
    exact hv z
  · exact ⟨u, hu, hle, rfl⟩

lemma const_le_perronEnvelope (r : ℝ) (z : ℂ) :
    min 0 (r - (1 / 2 : ℝ) * Real.log 2) ≤ perronEnvelope r z :=
  le_perronEnvelope (isSubharmonic_const _) (obstacle_ge_const r) z

/-- Vertical Lipschitz stability: `|V_{r_1}(z) - V_{r_2}(z)| ≤ |r_1 - r_2|`. -/
theorem perronEnvelope_lipschitz (r₁ r₂ : ℝ) (z : ℂ) :
    |perronEnvelope r₁ z - perronEnvelope r₂ z| ≤ |r₁ - r₂| := by
  have hone : ∀ a b : ℝ, perronEnvelope a z ≤ perronEnvelope b z + |a - b| := by
    intro a b
    conv_lhs => unfold perronEnvelope
    apply csSup_le
    · exact ⟨min 0 (a - (1 / 2 : ℝ) * Real.log 2), fun _ => min 0 (a - (1 / 2 : ℝ) * Real.log 2),
        isSubharmonic_const _, fun w => obstacle_ge_const a w, rfl⟩
    · rintro _ ⟨u, hu, hle, rfl⟩
      have hsub : IsSubharmonic (fun w => u w + (-|a - b|)) := isSubharmonic_add_const hu (-|a - b|)
      have hle' : ∀ w, u w + (-|a - b|) ≤ obstacle b w := by
        intro w
        have h1 : u w ≤ obstacle a w := hle w
        have h2 : obstacle a w ≤ obstacle b w + |a - b| := by
          unfold obstacle
          rcases le_total |w.re| (b + Real.log (max ‖Complex.cosh w‖ ‖Complex.sinh w‖)) with h | h
          · rw [min_eq_left h]
            exact le_trans (min_le_left _ _) (by linarith [abs_nonneg (a - b)])
          · rw [min_eq_right h]
            exact le_trans (min_le_right _ _) (by linarith [le_abs_self (a - b)])
        linarith
      have := le_perronEnvelope hsub hle' z
      linarith
  rw [abs_le]
  constructor
  · have := hone r₂ r₁
    rw [abs_sub_comm] at this
    linarith
  · linarith [hone r₁ r₂]

/-- Evenness in `y` of `perronEnvelope r (x + iy)`. -/
lemma perronEnvelope_even_y (r x y : ℝ) :
    perronEnvelope r ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hle : ∀ y' : ℝ, perronEnvelope r ((x : ℂ) + ((-y' : ℝ) : ℂ) * Complex.I) ≤
      perronEnvelope r ((x : ℂ) + (y' : ℂ) * Complex.I) := by
    intro y'
    conv_lhs => unfold perronEnvelope
    apply csSup_le
    · exact ⟨min 0 (r - (1 / 2 : ℝ) * Real.log 2), fun _ => min 0 (r - (1 / 2 : ℝ) * Real.log 2),
        isSubharmonic_const _, fun w => obstacle_ge_const r w, rfl⟩
    · rintro _ ⟨u, hu, hule, rfl⟩
      have hu' : IsSubharmonic (fun w => u (starRingEnd ℂ w)) := isSubharmonic_conj hu
      have hle' : ∀ w, u (starRingEnd ℂ w) ≤ obstacle r w := by
        intro w
        calc
          u (starRingEnd ℂ w) ≤ obstacle r (starRingEnd ℂ w) := hule _
          _ = obstacle r w := by
            have hw1 : starRingEnd ℂ w = (w.re : ℂ) + ((-w.im : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            have hw2 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
            conv_rhs => rw [hw2]
            rw [hw1, obstacle_even_y]
      have hval := le_perronEnvelope hu' hle' ((x : ℂ) + (y' : ℂ) * Complex.I)
      have hconj : starRingEnd ℂ ((x : ℂ) + (y' : ℂ) * Complex.I) =
          (x : ℂ) + ((-y' : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      simpa [hconj] using hval
  apply le_antisymm (hle y)
  simpa using hle (-y)

/-- `π/2`-periodicity in `y` of `perronEnvelope r (x + iy)`. -/
lemma perronEnvelope_periodic_y (r x y : ℝ) :
    perronEnvelope r ((x : ℂ) + ((y + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hshift : ∀ δ : ℝ, (∀ x' y' : ℝ, obstacle r ((x' : ℂ) + ((y' + δ : ℝ) : ℂ) * Complex.I) =
      obstacle r ((x' : ℂ) + (y' : ℂ) * Complex.I)) →
      ∀ y₀ : ℝ, perronEnvelope r ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I) ≤
        perronEnvelope r ((x : ℂ) + (y₀ : ℂ) * Complex.I) := by
    intro δ hper y₀
    conv_lhs => unfold perronEnvelope
    apply csSup_le
    · exact ⟨min 0 (r - (1 / 2 : ℝ) * Real.log 2), fun _ => min 0 (r - (1 / 2 : ℝ) * Real.log 2),
        isSubharmonic_const _, fun w => obstacle_ge_const r w, rfl⟩
    · rintro _ ⟨u, hu, hule, rfl⟩
      have hu' : IsSubharmonic (fun w => u (w + (δ : ℂ) * Complex.I)) :=
        isSubharmonic_translate hu ((δ : ℂ) * Complex.I)
      have hle' : ∀ w, u (w + (δ : ℂ) * Complex.I) ≤ obstacle r w := by
        intro w
        calc
          u (w + (δ : ℂ) * Complex.I) ≤ obstacle r (w + (δ : ℂ) * Complex.I) := hule _
          _ = obstacle r w := by
            have hw1 : w + (δ : ℂ) * Complex.I = (w.re : ℂ) + ((w.im + δ : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            have hw2 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
            conv_rhs => rw [hw2]
            rw [hw1, hper]
      have hval := le_perronEnvelope hu' hle' ((x : ℂ) + (y₀ : ℂ) * Complex.I)
      have hadd : ((x : ℂ) + (y₀ : ℂ) * Complex.I) + (δ : ℂ) * Complex.I =
          (x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simpa [hadd] using hval
  apply le_antisymm
  · exact hshift (Real.pi / 2) (obstacle_periodic_y r) y
  · have hneg : ∀ x' y' : ℝ, obstacle r ((x' : ℂ) + ((y' + (-(Real.pi / 2)) : ℝ) : ℂ) * Complex.I) =
        obstacle r ((x' : ℂ) + (y' : ℂ) * Complex.I) := by
      intro x' y'
      have := obstacle_periodic_y r x' (y' - Real.pi / 2)
      have heq1 : y' - Real.pi / 2 + Real.pi / 2 = y' := by ring
      have heq2 : y' + -(Real.pi / 2) = y' - Real.pi / 2 := by ring
      rw [heq1] at this
      rw [heq2, this]
    have hstep := hshift (-(Real.pi / 2)) hneg (y + Real.pi / 2)
    have heq : y + Real.pi / 2 + -(Real.pi / 2) = y := by ring
    rw [heq] at hstep
    exact hstep

lemma perronEnvelope_periodic_int_y (r x y : ℝ) (k : ℤ) :
    perronEnvelope r ((x : ℂ) + ((y + (k : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have heq : y + ((n + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (y + ((n : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [heq, perronEnvelope_periodic_y, ih]
  | pred n ih =>
    have hstep := perronEnvelope_periodic_y r x (y + ((-n - 1 : ℤ) : ℝ) * (Real.pi / 2))
    have heq : y + ((-n - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
        y + ((-n : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
    rw [heq] at hstep
    rw [← hstep, ih]

/-! ### Local-to-global subharmonicity via maximum principle and Fourier approximation -/

lemma circleAverage_norm_sub_sq (z w₀ : ℂ) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ => ‖ζ - z‖ ^ 2) w₀ r = ‖w₀ - z‖ ^ 2 + r ^ 2 := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have heq : ∀ θ : ℝ, ‖circleMap w₀ r θ - z‖ ^ 2 =
      (‖w₀ - z‖ ^ 2 + r ^ 2) +
        2 * r * ((w₀ - z).re * Real.cos θ + (w₀ - z).im * Real.sin θ) := by
    intro θ
    rw [circleMap, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  simp_rw [heq]
  have hint1 : IntervalIntegrable (fun _ : ℝ => ‖w₀ - z‖ ^ 2 + r ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => 2 * r * ((w₀ - z).re * Real.cos θ + (w₀ - z).im * Real.sin θ))
      volume 0 (2 * Real.pi) := by
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((Real.continuous_cos.const_mul _).intervalIntegrable _ _)
      ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp only [Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero, Real.cos_two_pi, Real.cos_zero,
    add_zero, sub_zero]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Maximum principle for upper-semicontinuous locally subharmonic functions on a closed disk. -/
theorem local_subharmonic_max_principle {v : ℂ → ℝ}
    (husc : UpperSemicontinuous v) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hloc : ∀ w ∈ Metric.ball z R, ∃ ρ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
      CircleIntegrable v w r ∧ v w ≤ Real.circleAverage v w r)
    {M : ℝ} (hbd : ∀ ζ ∈ Metric.sphere z R, v ζ ≤ M) :
    ∀ w ∈ Metric.closedBall z R, v w ≤ M := by
  by_contra hnot
  push Not at hnot
  obtain ⟨w, hw, hvw⟩ := hnot
  set δ : ℝ := v w - M
  have hδ : 0 < δ := by linarith
  set ε : ℝ := δ / (2 * R ^ 2)
  have hε : 0 < ε := by positivity
  let vε : ℂ → ℝ := fun ζ => v ζ + ε * ‖ζ - z‖ ^ 2
  have hvε_usc : UpperSemicontinuous vε :=
    husc.add (Continuous.upperSemicontinuous (by fun_prop))
  have hne : (Metric.closedBall z R).Nonempty := ⟨z, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨w₀, hw₀, hmax⟩ := (hvε_usc.upperSemicontinuousOn (Metric.closedBall z R)).exists_isMaxOn
    hne (isCompact_closedBall z R)
  have hvε_gt : M + ε * R ^ 2 < vε w₀ := by
    have h1 : vε w ≤ vε w₀ := hmax hw
    have h2 : v w ≤ vε w := by
      unfold vε
      have : 0 ≤ ε * ‖w - z‖ ^ 2 := by positivity
      linarith
    have h3 : ε * R ^ 2 = δ / 2 := by
      unfold ε
      field_simp [hR.ne']
    linarith
  have hw₀_ball : w₀ ∈ Metric.ball z R := by
    rw [Metric.mem_ball]
    have hle : dist w₀ z ≤ R := Metric.mem_closedBall.mp hw₀
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hsph : w₀ ∈ Metric.sphere z R := Metric.mem_sphere.mpr heq
      have hvw0 : v w₀ ≤ M := hbd w₀ hsph
      have hnorm : ‖w₀ - z‖ = R := by simpa [dist_eq_norm] using heq
      have : vε w₀ ≤ M + ε * R ^ 2 := by unfold vε; rw [hnorm]; linarith
      linarith
  obtain ⟨ρ, hρ, havg⟩ := hloc w₀ hw₀_ball
  set r : ℝ := min (ρ / 2) ((R - dist w₀ z) / 2)
  have hdist_lt : dist w₀ z < R := Metric.mem_ball.mp hw₀_ball
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hr_lt_ρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_ball : Metric.sphere w₀ r ⊆ Metric.closedBall z R := by
    intro ζ hζ
    rw [Metric.mem_sphere] at hζ
    rw [Metric.mem_closedBall]
    have h1 : r ≤ (R - dist w₀ z) / 2 := min_le_right _ _
    linarith [dist_triangle ζ w₀ z]
  obtain ⟨hint_v, hv_le⟩ := havg r ⟨hr_pos, hr_lt_ρ⟩
  have hint_sq : CircleIntegrable (fun ζ : ℂ => ε * ‖ζ - z‖ ^ 2) w₀ r :=
    (by fun_prop : Continuous _).continuousOn.circleIntegrable hr_pos.le
  have havg_vε : vε w₀ + ε * r ^ 2 ≤ Real.circleAverage vε w₀ r := by
    have hadd : Real.circleAverage vε w₀ r =
        Real.circleAverage v w₀ r + Real.circleAverage (fun ζ : ℂ => ε * ‖ζ - z‖ ^ 2) w₀ r :=
      Real.circleAverage_add hint_v hint_sq
    rw [hadd, circleAverage_const_mul, circleAverage_norm_sub_sq]
    unfold vε
    linarith
  have havg_le : Real.circleAverage vε w₀ r ≤ vε w₀ := by
    have hle_sph : ∀ ζ ∈ Metric.sphere w₀ |r|, vε ζ ≤ vε w₀ := by
      intro ζ hζ
      rw [abs_of_pos hr_pos] at hζ
      exact hmax (hr_ball hζ)
    have hmono := circleAverage_mono_le (hint_v.add hint_sq)
      (circleIntegrable_const (vε w₀) w₀ r) hle_sph
    exact hmono.trans_eq (Real.circleAverage_const (vε w₀) w₀ r)
  have hpos : 0 < ε * r ^ 2 := by positivity
  linarith

/-- Circle average of the real part of a complex polynomial `c * (ζ - z)^k` equals its value at center. -/
lemma circleAverage_re_holo_pow (z w : ℂ) (r : ℝ) (c : ℂ) (k : ℕ) :
    Real.circleAverage (fun ζ : ℂ => (c * (ζ - z) ^ k).re) w r = (c * (w - z) ^ k).re := by
  have hholo : Real.circleAverage (fun ζ : ℂ => c * (ζ - z) ^ k) w r = c * (w - z) ^ k := by
    apply circleAverage_of_differentiable_on_off_countable Set.countable_empty
    · exact (by fun_prop : Continuous _).continuousOn
    · intro ζ _; fun_prop
  have hre : Real.circleAverage (fun ζ : ℂ => (c * (ζ - z) ^ k).re) w r =
      (Real.circleAverage (fun ζ : ℂ => c * (ζ - z) ^ k) w r).re := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, Complex.real_smul]
    have hint : IntervalIntegrable (fun θ : ℝ => c * (circleMap w r θ - z) ^ k) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at this
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre, hholo]

/-- For any continuous `2π`-periodic function `φ : AddCircle (2π) → ℝ` with `u ≤ φ` on the circle
`S(z, R)`, a locally subharmonic function `u` obeys `u z ≤ (2π)⁻¹ ∫_0^{2π} φ(θ) dθ`. -/
lemma local_subharmonic_le_continuous_circleAvg {u : ℂ → ℝ}
    (husc : UpperSemicontinuous u) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hloc : ∀ w ∈ Metric.ball z R, ∃ ρ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
      CircleIntegrable u w r ∧ u w ≤ Real.circleAverage u w r)
    (φ : C(AddCircle (2 * Real.pi), ℝ))
    (hle : ∀ θ : ℝ, u (circleMap z R θ) ≤ φ (θ : AddCircle (2 * Real.pi))) :
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (θ : AddCircle (2 * Real.pi)) := by
  -- Show `u z ≤ (2π)⁻¹ ∫ φ + ε` for every `ε > 0` via Fourier trigonometric approximation
  apply le_of_forall_pos_le_add
  intro ε hε
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let φC : C(AddCircle (2 * Real.pi), ℂ) := ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ φ
  have hmem : φC ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  -- Get a finite linear combination `P = ∑_{k ∈ s} c_k * fourier k` within `ε / 2` of `φC`
  obtain ⟨P, hP_span, hP_dist⟩ := Metric.mem_closure_iff.mp
    (show φC ∈ closure (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) : Set _) from hmem)
    (ε / 2) (by linarith)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨coeffs, hcoeffs⟩ := hP_span
  -- Replace negative frequencies `k < 0` by `-k > 0` via conjugation, yielding a holomorphic polynomial `Q`
  -- `Q(ζ) = ∑_{k ∈ coeffs.support} (if 0 ≤ k then coeffs k * ((ζ - z) / R)^k.toNat else conj(coeffs k) * ((ζ - z) / R)^(-k).toNat) + ε/2`
  let Q : ℂ → ℂ := fun ζ =>
    (∑ k ∈ coeffs.support,
      if 0 ≤ k then coeffs k * ((ζ - z) / (R : ℂ)) ^ k.toNat
      else starRingEnd ℂ (coeffs k) * ((ζ - z) / (R : ℂ)) ^ (-k).toNat) + ((ε / 2 : ℝ) : ℂ)
  -- On the circle `ζ = circleMap z R θ`, `(Q ζ).re = (P θ).re + ε / 2`
  have hQ_circle : ∀ θ : ℝ, (Q (circleMap z R θ)).re = (P (θ : AddCircle (2 * Real.pi))).re + ε / 2 := by
    intro θ
    have hPθ : P (θ : AddCircle (2 * Real.pi)) =
        ∑ k ∈ coeffs.support, coeffs k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← hcoeffs, Finsupp.sum]
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, fourier_coe_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      field_simp [hpi]
      push_cast; ring
    have hbase : (circleMap z R θ - z) / (R : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [circleMap, add_sub_cancel_left]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp [hRc]
    unfold Q
    rw [hPθ, Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbase]
    split_ifs with hk
    · rw [← Complex.exp_nat_mul]
      have hkn : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hkn]
    · push Not at hk
      rw [← Complex.exp_nat_mul]
      have hkn : ((-k).toNat : ℂ) = (-k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hkn]
      have hconj : starRingEnd ℂ (coeffs k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) =
          starRingEnd ℂ (coeffs k) * Complex.exp ((-k : ℂ) * ((θ : ℂ) * Complex.I)) := by
        rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hkconj : starRingEnd ℂ (k : ℂ) = (k : ℂ) := by
          simpa using (Complex.conj_ofReal (k : ℝ))
        rw [hkconj]
        congr 2
        ring
      rw [← hconj, Complex.conj_re]
  -- Hence on `S(z, R)`, `u ζ ≤ (Q ζ).re`, and `(Q ζ).re ≤ φ θ + ε`
  have hu_le_Q : ∀ ζ ∈ Metric.sphere z R, u ζ - (Q ζ).re ≤ 0 := by
    intro ζ hζ
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, circleMap z R θ = ζ := by
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      refine ⟨Complex.arg (ζ - z), ?_⟩
      rw [circleMap, ← hζ, Complex.norm_mul_exp_arg_mul_I]
      ring
    rw [hQ_circle θ]
    have hdist_θ : ‖(φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi))‖ < ε / 2 := by
      have h1 : dist (φC (θ : AddCircle (2 * Real.pi))) (P (θ : AddCircle (2 * Real.pi))) ≤ dist φC P :=
        ContinuousMap.dist_apply_le_dist _
      rw [dist_eq_norm] at h1
      exact lt_of_le_of_lt h1 (by simpa [dist_comm] using hP_dist)
    have hre_diff : |φ (θ : AddCircle (2 * Real.pi)) - (P (θ : AddCircle (2 * Real.pi))).re| ≤
        ‖(φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi))‖ := by
      simpa using Complex.abs_re_le_norm ((φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi)))
    have h1 := hle θ
    linarith [(abs_le.mp (le_trans hre_diff hdist_θ.le)).2]
  have hQ_holo : Differentiable ℂ Q := by
    unfold Q
    refine Differentiable.add ?_ (differentiable_const _)
    exact Differentiable.fun_sum fun k _ => by split_ifs <;> fun_prop
  have hQ_cont : Continuous Q := hQ_holo.continuous
  -- `u - Re(Q)` is locally subharmonic since `Re(Q)` is harmonic!
  have hQ_harm : ∀ w : ℂ, ∀ r : ℝ, Real.circleAverage (fun ζ => (Q ζ).re) w r = (Q w).re := by
    intro w r
    have h1 : Real.circleAverage Q w r = Q w := by
      apply circleAverage_of_differentiable_on_off_countable Set.countable_empty
      · exact hQ_cont.continuousOn
      · intro ζ _; exact hQ_holo ζ
    have hre : Real.circleAverage (fun ζ => (Q ζ).re) w r = (Real.circleAverage Q w r).re := by
      rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, Complex.real_smul]
      have hint : IntervalIntegrable (fun θ : ℝ => Q (circleMap w r θ)) volume 0 (2 * Real.pi) :=
        (hQ_cont.comp (continuous_circleMap w r)).intervalIntegrable _ _
      have := Complex.reCLM.intervalIntegral_comp_comm hint
      simp only [Complex.reCLM_apply] at this
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, h1]
  have hloc_diff : ∀ w ∈ Metric.ball z R, ∃ ρ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
      CircleIntegrable (fun ζ => u ζ - (Q ζ).re) w r ∧
      u w - (Q w).re ≤ Real.circleAverage (fun ζ => u ζ - (Q ζ).re) w r := by
    intro w hw
    obtain ⟨ρ, hρ, h⟩ := hloc w hw
    refine ⟨ρ, hρ, fun r hr => ?_⟩
    obtain ⟨hint_u, hu_le⟩ := h r hr
    have hint_Q : CircleIntegrable (fun ζ => (Q ζ).re) w r :=
      (Complex.continuous_re.comp hQ_cont).continuousOn.circleIntegrable hr.1.le
    refine ⟨hint_u.sub hint_Q, ?_⟩
    have hsub := Real.circleAverage_sub hint_u hint_Q
    change u w - (Q w).re ≤ Real.circleAverage (u - fun ζ => (Q ζ).re) w r
    rw [hsub, hQ_harm w r]
    linarith
  have husc_diff : UpperSemicontinuous (fun ζ => u ζ - (Q ζ).re) := by
    have hcontQ : Continuous (fun ζ => -(Q ζ).re) := (Complex.continuous_re.comp hQ_cont).neg
    simpa [sub_eq_add_neg] using husc.add hcontQ.upperSemicontinuous
  have hmax := local_subharmonic_max_principle husc_diff hR hloc_diff hu_le_Q z (Metric.mem_closedBall_self hR.le)
  -- So `u z ≤ (Q z).re = circleAverage (Re Q) z R ≤ (2π)⁻¹ ∫ φ + ε`
  have hQz : (Q z).re = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Q (circleMap z R θ)).re := by
    rw [← hQ_harm z R, Real.circleAverage_def, smul_eq_mul]
  have hQ_le_φ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (Q (circleMap z R θ)).re ≤ φ (θ : AddCircle (2 * Real.pi)) + ε := by
    intro θ _
    rw [hQ_circle θ]
    have hdist_θ : ‖(φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi))‖ < ε / 2 := by
      have h1 : dist (φC (θ : AddCircle (2 * Real.pi))) (P (θ : AddCircle (2 * Real.pi))) ≤ dist φC P :=
        ContinuousMap.dist_apply_le_dist _
      rw [dist_eq_norm] at h1
      exact lt_of_le_of_lt h1 (by simpa [dist_comm] using hP_dist)
    have hre_diff : |φ (θ : AddCircle (2 * Real.pi)) - (P (θ : AddCircle (2 * Real.pi))).re| ≤
        ‖(φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi))‖ := by
      simpa using Complex.abs_re_le_norm ((φ (θ : AddCircle (2 * Real.pi)) : ℂ) - P (θ : AddCircle (2 * Real.pi)))
    linarith [(abs_le.mp (le_trans hre_diff hdist_θ.le)).1]
  have hint_Q : IntervalIntegrable (fun θ : ℝ => (Q (circleMap z R θ)).re) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_re.comp hQ_cont).comp (continuous_circleMap z R)).intervalIntegrable _ _
  have hint_φ : IntervalIntegrable (fun θ : ℝ => φ (θ : AddCircle (2 * Real.pi))) volume 0 (2 * Real.pi) :=
    (φ.continuous.comp (QuotientAddGroup.continuous_mk)).intervalIntegrable _ _
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Q (circleMap z R θ)).re ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (φ (θ : AddCircle (2 * Real.pi)) + ε) :=
    intervalIntegral.integral_mono_on (by positivity) hint_Q (hint_φ.add intervalIntegrable_const) hQ_le_φ
  rw [intervalIntegral.integral_add hint_φ intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at hmul
  linarith

/-- **Local-to-global subharmonicity:** An upper semicontinuous function on `ℂ` that is
integrable on every circle and satisfies the local circle sub-mean-value inequality at every
point is globally subharmonic. -/
theorem isSubharmonic_of_local {u : ℂ → ℝ}
    (husc : UpperSemicontinuous u)
    (hint : ∀ z : ℂ, ∀ R : ℝ, 0 < R → CircleIntegrable u z R)
    (hloc : ∀ z : ℂ, ∃ ρ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ρ, u z ≤ Real.circleAverage u z r) :
    IsSubharmonic u := by
  refine ⟨husc, fun z R hR => ⟨hint z R hR, ?_⟩⟩
  -- Approximate `u` on `S(z, R)` from above by Lipschitz continuous `2π`-periodic functions `φ_n`
  have hcomp_S : IsCompact (Metric.sphere z R) := isCompact_sphere z R
  have hne_S : (Metric.sphere z R).Nonempty :=
    ⟨circleMap z R 0, circleMap_mem_sphere z hR.le 0⟩
  obtain ⟨ζmax, hζmax, hM_max⟩ := (husc.upperSemicontinuousOn (Metric.sphere z R)).exists_isMaxOn hne_S hcomp_S
  let M : ℝ := u ζmax
  have hM : ∀ ζ ∈ Metric.sphere z R, u ζ ≤ M := fun ζ hζ => hM_max hζ
  -- Define `ψ_n(w) = sSup { u ζ - n * dist w ζ | ζ ∈ S(z, R) }` on `ℂ`
  let ψ : ℕ → ℂ → ℝ := fun n w =>
    sSup ((fun ζ : ℂ => u ζ - (n : ℝ) * dist w ζ) '' Metric.sphere z R)
  have hψ_bdd : ∀ (n : ℕ) (w : ℂ), BddAbove ((fun ζ : ℂ => u ζ - (n : ℝ) * dist w ζ) '' Metric.sphere z R) := by
    intro n w
    refine ⟨M, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    have : 0 ≤ (n : ℝ) * dist w ζ := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    linarith [hM ζ hζ]
  have hψ_ge : ∀ n (ζ : ℂ), ζ ∈ Metric.sphere z R → u ζ ≤ ψ n ζ := by
    intro n ζ hζ
    unfold ψ
    have := le_csSup (hψ_bdd n ζ) ⟨ζ, hζ, rfl⟩
    simpa [dist_self] using this
  have hψ_le_M : ∀ n w, ψ n w ≤ M := by
    intro n w
    unfold ψ
    apply csSup_le (hne_S.image _)
    rintro _ ⟨ζ, hζ, rfl⟩
    have : 0 ≤ (n : ℝ) * dist w ζ := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    linarith [hM ζ hζ]
  have hψ_lip : ∀ n w₁ w₂, |ψ n w₁ - ψ n w₂| ≤ (n : ℝ) * dist w₁ w₂ := by
    intro n w₁ w₂
    have hone : ∀ a b, ψ n a ≤ ψ n b + (n : ℝ) * dist a b := by
      intro a b
      unfold ψ
      apply csSup_le (hne_S.image _)
      rintro _ ⟨ζ, hζ, rfl⟩
      have h1 : u ζ - (n : ℝ) * dist b ζ ≤ ψ n b := le_csSup (hψ_bdd n b) ⟨ζ, hζ, rfl⟩
      have htri : dist b ζ ≤ dist b a + dist a ζ := dist_triangle b a ζ
      rw [dist_comm b a] at htri
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [abs_le]
    constructor
    · have := hone w₂ w₁; rw [dist_comm] at this; linarith
    · linarith [hone w₁ w₂]
  have hψ_cont : ∀ n, Continuous (ψ n) := by
    intro n
    rw [Metric.continuous_iff]
    intro w ε hε
    refine ⟨ε / ((n : ℝ) + 1), by positivity, fun w' hw' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hψ_lip n w' w
    have h2 : (n : ℝ) * dist w' w < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hd : 0 ≤ dist w' w := dist_nonneg
      nlinarith
    have h3 : ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) = ε := by
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [this]
    linarith
  -- Pointwise convergence `ψ n ζ → u ζ` for every `ζ ∈ S(z, R)`
  have hψ_tendsto : ∀ ζ ∈ Metric.sphere z R, Tendsto (fun n => ψ n ζ) atTop (nhds (u ζ)) := by
    intro ζ hζ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ w in nhds ζ, u w < u ζ + ε / 2 := husc ζ (u ζ + ε / 2) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    obtain ⟨N, hN⟩ := exists_nat_gt ((M - u ζ) / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hψ_ge n ζ hζ))]
    have hle : ψ n ζ ≤ u ζ + ε / 2 := by
      unfold ψ
      apply csSup_le (hne_S.image _)
      rintro _ ⟨ξ, hξ, rfl⟩
      by_cases hclose : dist ξ ζ < δ
      · have h1 : u ξ < u ζ + ε / 2 := hball (Metric.mem_ball.mpr hclose)
        have h2 : 0 ≤ (n : ℝ) * dist ζ ξ := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
        linarith
      · push Not at hclose
        rw [dist_comm] at hclose
        have hn_gt : (M - u ζ) / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have hmul : M - u ζ < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt
        have hmul2 : (n : ℝ) * δ ≤ (n : ℝ) * dist ζ ξ :=
          mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg n)
        linarith [hM ξ hξ]
    linarith
  -- For each `n`, descend `θ ↦ ψ n (circleMap z R θ)` to `AddCircle (2π)`
  have hcircle_per : ∀ n (θ : ℝ), ψ n (circleMap z R (θ + 2 * Real.pi)) = ψ n (circleMap z R θ) := by
    intro n θ
    congr 1
    have harg : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
    simp only [circleMap, harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hle_n : ∀ n : ℕ, u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ n (circleMap z R θ) := by
    intro n
    have hper : Function.Periodic (fun θ : ℝ => ψ n (circleMap z R θ)) (2 * Real.pi) := hcircle_per n
    have hcont_lift : Continuous hper.lift := by
      rw [continuous_coinduced_dom]
      convert (hψ_cont n).comp (continuous_circleMap z R) using 1
      ext θ
      exact hper.lift_coe θ
    let φn : C(AddCircle (2 * Real.pi), ℝ) := ⟨hper.lift, hcont_lift⟩
    have hφ_eq : ∀ θ : ℝ, φn (θ : AddCircle (2 * Real.pi)) = ψ n (circleMap z R θ) :=
      fun θ => hper.lift_coe θ
    have hres := local_subharmonic_le_continuous_circleAvg husc hR
      (fun w _ => by
        obtain ⟨ρ, hρ, h⟩ := hloc w
        exact ⟨ρ, hρ, fun r hr => ⟨hint w r hr.1, h r hr⟩⟩)
      φn (fun θ => by rw [hφ_eq]; exact hψ_ge n _ (circleMap_mem_sphere z hR.le θ))
    simpa [hφ_eq] using hres
  -- Let `n → ∞` by Dominated Convergence on `[0, 2π]`
  have hlim : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ n (circleMap z R θ))
      atTop (nhds (Real.circleAverage u z R)) := by
    rw [Real.circleAverage_def, smul_eq_mul]
    apply Tendsto.const_mul
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun θ => max |M| |u (circleMap z R θ)|)
    · exact Filter.Eventually.of_forall fun n =>
        ((hψ_cont n).comp (continuous_circleMap z R)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun θ _ => ?_
      have hmem : circleMap z R θ ∈ Metric.sphere z R := circleMap_mem_sphere z hR.le θ
      have h1 : u (circleMap z R θ) ≤ ψ n (circleMap z R θ) := hψ_ge n _ hmem
      have h2 : ψ n (circleMap z R θ) ≤ M := hψ_le_M n _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (u (circleMap z R θ)), le_max_right |M| |u (circleMap z R θ)|]
      · exact le_trans h2 (le_trans (le_abs_self M) (le_max_left |M| |u (circleMap z R θ)|))
    · exact ⟨(intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => |M|) volume 0 (2 * Real.pi)).1.sup
        (hint z R hR).abs.1,
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => |M|) volume 0 (2 * Real.pi)).2.sup
        (hint z R hR).abs.2⟩
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      exact hψ_tendsto _ (circleMap_mem_sphere z hR.le θ)
  exact ge_of_tendsto' hlim hle_n

/-! ### Subharmonicity of `perronEnvelope r` and Theorem 2(c) (Unconditional Strip Monotonicity) -/

/-- Upper semicontinuous regularization `V_r^*(z) = limsup_{w → z} V_r(w)`. -/
noncomputable def perronReg (r : ℝ) (z : ℂ) : ℝ :=
  Filter.limsup (perronEnvelope r) (nhds z)

lemma perronEnvelope_isBoundedUnder (r : ℝ) (z : ℂ) :
    Filter.IsBoundedUnder (· ≤ ·) (nhds z) (perronEnvelope r) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn
    (obstacle_continuous r).continuousOn
  refine ⟨M, Filter.eventually_map.mpr (Filter.eventually_of_mem (Metric.closedBall_mem_nhds z one_pos) fun w hw => ?_)⟩
  have hle := hM w hw
  rw [Real.norm_eq_abs] at hle
  exact le_trans (perronEnvelope_le_obstacle r w) (le_trans (le_abs_self _) hle)

lemma perronEnvelope_isCoboundedUnder (r : ℝ) (z : ℂ) :
    Filter.IsCoboundedUnder (· ≤ ·) (nhds z) (perronEnvelope r) := by
  refine ⟨min 0 (r - (1 / 2 : ℝ) * Real.log 2), fun a ha => ?_⟩
  rw [Filter.eventually_map] at ha
  exact le_trans (const_le_perronEnvelope r z) ha.self_of_nhds

lemma perronEnvelope_le_perronReg (r : ℝ) (z : ℂ) :
    perronEnvelope r z ≤ perronReg r z := by
  unfold perronReg
  obtain ⟨M, hM⟩ := perronEnvelope_isBoundedUnder r z
  exact le_csInf ⟨M, hM⟩ (fun b hb => (Filter.eventually_map.mp hb).self_of_nhds)

lemma perronReg_le_obstacle (r : ℝ) (z : ℂ) : perronReg r z ≤ obstacle r z := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  unfold perronReg
  apply Filter.limsup_le_of_le (perronEnvelope_isCoboundedUnder r z)
  have hcont := (obstacle_continuous r).continuousAt (x := z)
  have hev : ∀ᶠ w in nhds z, obstacle r w < b := hcont.eventually (Iio_mem_nhds hb)
  filter_upwards [hev] with w hw
  exact le_trans (perronEnvelope_le_obstacle r w) hw.le

lemma const_le_perronReg (r : ℝ) (z : ℂ) :
    min 0 (r - (1 / 2 : ℝ) * Real.log 2) ≤ perronReg r z :=
  le_trans (const_le_perronEnvelope r z) (perronEnvelope_le_perronReg r z)

lemma perronReg_upperSemicontinuous (r : ℝ) : UpperSemicontinuous (perronReg r) := by
  intro z b hb
  obtain ⟨b', h1, h2⟩ := exists_between hb
  have hev : ∀ᶠ w in nhds z, perronEnvelope r w < b' :=
    Filter.eventually_lt_of_limsup_lt h1 (perronEnvelope_isBoundedUnder r z)
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hev
  filter_upwards [hUopen.mem_nhds hzU] with w hw
  have hle : perronReg r w ≤ b' := by
    unfold perronReg
    apply Filter.limsup_le_of_le (perronEnvelope_isCoboundedUnder r w)
    exact Filter.eventually_of_mem (hUopen.mem_nhds hw) fun ζ hζ => (hUsub hζ).le
  exact lt_of_le_of_lt hle h2

lemma circleIntegrable_of_usc_bounded {u : ℂ → ℝ} (hu : UpperSemicontinuous u)
    {c₀ : ℝ} (hlo : ∀ w, c₀ ≤ u w) {r : ℝ} (hhi : ∀ w, u w ≤ obstacle r w)
    (z : ℂ) (ρ : ℝ) : CircleIntegrable u z ρ := by
  have hmeas : Measurable (fun θ : ℝ => u (circleMap z ρ θ)) :=
    hu.measurable.comp (continuous_circleMap z ρ).measurable
  obtain ⟨M, hM⟩ := (isCompact_closedBall z (|ρ| + 1)).exists_bound_of_continuousOn
    (obstacle_continuous r).continuousOn
  have hbdd : ∀ θ : ℝ, ‖u (circleMap z ρ θ)‖ ≤ max |c₀| M := by
    intro θ
    set w := circleMap z ρ θ
    have hw : w ∈ Metric.closedBall z (|ρ| + 1) := by
      simp only [Metric.mem_closedBall, dist_eq_norm, w, circleMap, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have h1 : c₀ ≤ u w := hlo w
    have h2 : u w ≤ M := le_trans (hhi w) (le_trans (le_abs_self _) (hM w hw))
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le c₀, le_max_left |c₀| M]
    · exact le_trans h2 (le_max_right |c₀| M)
  have hIoc : IntegrableOn (fun θ : ℝ => u (circleMap z ρ θ)) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    IntegrableOn.of_bound (measure_Ioc_lt_top (a := 0) (b := 2 * Real.pi))
      hmeas.aestronglyMeasurable (max |c₀| M) (Filter.Eventually.of_forall hbdd)
  exact ⟨hIoc, by simp [IntegrableOn, Set.Ioc_eq_empty (by linarith [Real.pi_pos] : ¬ 2 * Real.pi < 0)]⟩

/-- The Perron envelope `V_r` is subharmonic on `ℂ`. -/
theorem perronEnvelope_isSubharmonic (r : ℝ) : IsSubharmonic (perronEnvelope r) := by
  have hreg : IsSubharmonic (perronReg r) := by
    refine ⟨perronReg_upperSemicontinuous r, fun z ρ hρ => ?_⟩
    have hint := circleIntegrable_of_usc_bounded (perronReg_upperSemicontinuous r)
      (const_le_perronReg r) (perronReg_le_obstacle r) z ρ
    refine ⟨hint, ?_⟩
    -- For every `w ∈ ℂ`, `perronEnvelope r w ≤ circleAverage (perronReg r) w ρ`
    have hV_le : ∀ w : ℂ, perronEnvelope r w ≤ Real.circleAverage (perronReg r) w ρ := by
      intro w
      unfold perronEnvelope
      apply csSup_le
      · exact ⟨min 0 (r - (1 / 2 : ℝ) * Real.log 2), fun _ => min 0 (r - (1 / 2 : ℝ) * Real.log 2),
          isSubharmonic_const _, fun ζ => obstacle_ge_const r ζ, rfl⟩
      · rintro _ ⟨u, hu, hule, rfl⟩
        obtain ⟨hint_u, hu_le⟩ := hu.2 w ρ hρ
        have hint_reg := circleIntegrable_of_usc_bounded (perronReg_upperSemicontinuous r)
          (const_le_perronReg r) (perronReg_le_obstacle r) w ρ
        refine le_trans hu_le (circleAverage_mono_le hint_u hint_reg fun ζ _ => ?_)
        exact le_trans (le_perronEnvelope hu hule ζ) (perronEnvelope_le_perronReg r ζ)
    -- Use `perronReg r z = limsup_{w → z} V_r(w) ≤ limsup_{w → z} circleAverage (perronReg r) w ρ ≤ circleAverage (perronReg r) z ρ`
    -- Choose a sequence `w_n → z` with `V_r(w_n) → perronReg r z`
    have hex_seq : ∃ w : ℕ → ℂ, Tendsto w atTop (nhds z) ∧
        Tendsto (fun n => perronEnvelope r (w n)) atTop (nhds (perronReg r z)) := by
      have hbdd : Filter.IsBoundedUnder (· ≤ ·) (nhds z) (perronEnvelope r) :=
        perronEnvelope_isBoundedUnder r z
      have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (nhds z) (perronEnvelope r) :=
        perronEnvelope_isCoboundedUnder r z
      -- For each `n : ℕ`, there is `w_n ∈ ball z (1/(n+1))` with `perronReg r z - 1/(n+1) < V_r(w_n)`
      -- and for large `n`, `V_r(w_n) < perronReg r z + 1/(n+1)`!
      have hex_n : ∀ n : ℕ, ∃ w ∈ Metric.ball z ((n : ℝ) + 1)⁻¹,
          perronReg r z - ((n : ℝ) + 1)⁻¹ < perronEnvelope r w := by
        intro n
        by_contra hall
        push Not at hall
        have hle : perronReg r z ≤ perronReg r z - ((n : ℝ) + 1)⁻¹ := by
          unfold perronReg
          apply Filter.limsup_le_of_le hcobdd
          exact Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hall
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      choose w hw_ball hw_gt using hex_n
      have hw_tend : Tendsto w atTop (nhds z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N, fun n hn => ?_⟩
        have h1 : dist (w n) z < ((n : ℝ) + 1)⁻¹ := Metric.mem_ball.mp (hw_ball n)
        have h2 : ((n : ℝ) + 1)⁻¹ < ε := by
          rw [inv_lt_comm₀ (by positivity) hε]
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        linarith
      have hV_tend : Tendsto (fun n => perronEnvelope r (w n)) atTop (nhds (perronReg r z)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev : ∀ᶠ ζ in nhds z, perronEnvelope r ζ < perronReg r z + ε :=
          Filter.eventually_lt_of_limsup_lt (show Filter.limsup (perronEnvelope r) (nhds z) < perronReg r z + ε by unfold perronReg; linarith) hbdd
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hw_tend.eventually hev)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt ε⁻¹
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have hhi : perronEnvelope r (w n) < perronReg r z + ε := hN₁ n (le_of_max_le_left hn)
        have hlo : perronReg r z - ε < perronEnvelope r (w n) := by
          have h1 := hw_gt n
          have h2 : ((n : ℝ) + 1)⁻¹ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]
            have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
            linarith
          linarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact ⟨w, hw_tend, hV_tend⟩
    obtain ⟨w, hw_tend, hV_tend⟩ := hex_seq
    -- Apply Fatou's lemma to `M - perronReg r (circleMap (w n) ρ θ) ≥ 0` on `Ioc 0 (2π)`
    obtain ⟨M, hM⟩ := (isCompact_closedBall z (ρ + 1)).exists_bound_of_continuousOn
      (obstacle_continuous r).continuousOn
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hw_tend.eventually (Metric.ball_mem_nhds z one_pos))
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let g : ℕ → ℝ → ENNReal := fun n θ =>
      ENNReal.ofReal (M - perronReg r (circleMap (w (n + N₀)) ρ θ))
    have hg_meas : ∀ n, Measurable (g n) := fun n =>
      ENNReal.measurable_ofReal.comp (measurable_const.sub
        ((perronReg_upperSemicontinuous r).measurable.comp (continuous_circleMap (w (n + N₀)) ρ).measurable))
    have hnonneg : ∀ n θ, 0 ≤ M - perronReg r (circleMap (w (n + N₀)) ρ θ) := by
      intro n θ
      have hdist : dist (circleMap (w (n + N₀)) ρ θ) z ≤ ρ + 1 := by
        have h1 : dist (circleMap (w (n + N₀)) ρ θ) (w (n + N₀)) = ρ := by
          rw [dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hρ, Complex.norm_exp_ofReal_mul_I, mul_one]
        have h2 : dist (w (n + N₀)) z < 1 := Metric.mem_ball.mp (hN₀ (n + N₀) (Nat.le_add_left _ _))
        linarith [dist_triangle (circleMap (w (n + N₀)) ρ θ) (w (n + N₀)) z]
      have hle := hM _ (Metric.mem_closedBall.mpr hdist)
      rw [Real.norm_eq_abs] at hle
      have hle2 := perronReg_le_obstacle r (circleMap (w (n + N₀)) ρ θ)
      linarith [le_abs_self (obstacle r (circleMap (w (n + N₀)) ρ θ))]
    have hnonneg_z : ∀ θ, 0 ≤ M - perronReg r (circleMap z ρ θ) := by
      intro θ
      have hdist : dist (circleMap z ρ θ) z ≤ ρ + 1 := by
        rw [dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      have hle := hM _ (Metric.mem_closedBall.mpr hdist)
      rw [Real.norm_eq_abs] at hle
      have hle2 := perronReg_le_obstacle r (circleMap z ρ θ)
      linarith [le_abs_self (obstacle r (circleMap z ρ θ))]
    -- Pointwise `ENNReal.ofReal (M - perronReg r (circleMap z ρ θ)) ≤ liminf_n g n θ` by USC of `perronReg r`
    have hpt : ∀ θ, ENNReal.ofReal (M - perronReg r (circleMap z ρ θ)) ≤ Filter.liminf (fun n => g n θ) atTop := by
      intro θ
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      -- Since `a < ENNReal.ofReal (M - V_r^*(ζ))`, write `a = ENNReal.ofReal b` with `b < M - V_r^*(ζ)`
      have ha_ne : a ≠ ⊤ := ne_top_of_lt ha
      have hpos : 0 < M - perronReg r (circleMap z ρ θ) := by
        by_contra hle
        push Not at hle
        have h0 : ENNReal.ofReal (M - perronReg r (circleMap z ρ θ)) = 0 := ENNReal.ofReal_eq_zero.mpr hle
        rw [h0] at ha
        exact not_lt_zero ha
      have htoReal : a.toReal < M - perronReg r (circleMap z ρ θ) := by
        have h1 : ENNReal.ofReal a.toReal < ENNReal.ofReal (M - perronReg r (circleMap z ρ θ)) := by
          simpa [ENNReal.ofReal_toReal ha_ne] using ha
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp h1
      have husc_at : ∀ᶠ ζ in nhds (circleMap z ρ θ), perronReg r ζ < M - a.toReal :=
        perronReg_upperSemicontinuous r (circleMap z ρ θ) (M - a.toReal) (by linarith)
      have htend_θ : Tendsto (fun n => circleMap (w (n + N₀)) ρ θ) atTop (nhds (circleMap z ρ θ)) := by
        have hshift := hw_tend.comp (tendsto_add_atTop_nat N₀)
        simpa [circleMap] using hshift.add tendsto_const_nhds
      have hev_n : ∀ᶠ n in atTop, a ≤ g n θ := by
        filter_upwards [htend_θ.eventually husc_at] with n hn
        rw [← ENNReal.ofReal_toReal ha_ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev_n
    have hfatou : ∫⁻ θ, Filter.liminf (fun n => g n θ) atTop ∂μ ≤
        Filter.liminf (fun n => ∫⁻ θ, g n θ ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le hg_meas
    have hle_lint : ∫⁻ θ, ENNReal.ofReal (M - perronReg r (circleMap z ρ θ)) ∂μ ≤
        Filter.liminf (fun n => ∫⁻ θ, g n θ ∂μ) atTop :=
      le_trans (lintegral_mono hpt) hfatou
    -- Convert `lintegral` back to `intervalIntegral`
    have hint_diff : ∀ w' : ℂ, (∀ θ, 0 ≤ M - perronReg r (circleMap w' ρ θ)) →
        ∫⁻ θ, ENNReal.ofReal (M - perronReg r (circleMap w' ρ θ)) ∂μ =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - perronReg r (circleMap w' ρ θ))) := by
      intro w' hnn
      have hint_w : IntegrableOn (fun θ => M - perronReg r (circleMap w' ρ θ))
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        ((intervalIntegrable_const.sub (circleIntegrable_of_usc_bounded (perronReg_upperSemicontinuous r)
          (const_le_perronReg r) (perronReg_le_obstacle r) w' ρ)).1)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_w (Filter.Eventually.of_forall hnn),
        intervalIntegral.integral_of_le (by positivity)]
    have hlim_rhs : ∀ n, ∫⁻ θ, g n θ ∂μ ≤
        ENNReal.ofReal (2 * Real.pi * (M - perronEnvelope r (w (n + N₀)))) := by
      intro n
      rw [hint_diff (w (n + N₀)) (hnonneg n)]
      apply ENNReal.ofReal_le_ofReal
      have hint_w := circleIntegrable_of_usc_bounded (perronReg_upperSemicontinuous r)
        (const_le_perronReg r) (perronReg_le_obstacle r) (w (n + N₀)) ρ
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_w,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h1 := hV_le (w (n + N₀))
      rw [Real.circleAverage_def, smul_eq_mul] at h1
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
      rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at h2
      linarith
    have hlim_bound : Filter.liminf (fun n => ∫⁻ θ, g n θ ∂μ) atTop ≤
        ENNReal.ofReal (2 * Real.pi * (M - perronReg r z)) := by
      have htend_en : Tendsto (fun n => ENNReal.ofReal (2 * Real.pi * (M - perronEnvelope r (w (n + N₀)))))
          atTop (nhds (ENNReal.ofReal (2 * Real.pi * (M - perronReg r z)))) := by
        have h1 := hV_tend.comp (tendsto_add_atTop_nat N₀)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub h1).const_mul (2 * Real.pi))
      calc
        Filter.liminf (fun n => ∫⁻ θ, g n θ ∂μ) atTop
            ≤ Filter.liminf (fun n => ENNReal.ofReal (2 * Real.pi * (M - perronEnvelope r (w (n + N₀))))) atTop :=
              Filter.liminf_le_liminf (Filter.Eventually.of_forall hlim_rhs)
        _ = ENNReal.ofReal (2 * Real.pi * (M - perronReg r z)) := htend_en.liminf_eq
    have hfinal := le_trans hle_lint hlim_bound
    rw [hint_diff z hnonneg_z] at hfinal
    have hM_ge_reg : 0 ≤ 2 * Real.pi * (M - perronReg r z) := by
      have h1 : perronReg r z ≤ M := by
        have hMz := hM z (Metric.mem_closedBall_self (by linarith))
        rw [Real.norm_eq_abs] at hMz
        linarith [perronReg_le_obstacle r z, le_abs_self (obstacle r z)]
      have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      nlinarith
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM_ge_reg).mp hfinal
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hreal
    rw [Real.circleAverage_def, smul_eq_mul]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [le_inv_mul_iff₀ hpi]
    linarith
  have heq : perronReg r = perronEnvelope r := by
    ext z
    apply le_antisymm
    · exact le_perronEnvelope hreg (perronReg_le_obstacle r) z
    · exact perronEnvelope_le_perronReg r z
  rw [← heq]
  exact hreg

/-- **Theorem 2(c) (Unconditional Strip Monotonicity):**
For every `r ∈ ℝ` and `x ∈ ℝ`, the function `y ↦ V_r(x + iy)` is even, `π/2`-periodic,
and nonincreasing on `[0, π/4]`. -/
theorem perronEnvelope_strip_monotonicity (r x : ℝ) :
    (∀ y : ℝ, perronEnvelope r ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
    (∀ y : ℝ, perronEnvelope r ((x : ℂ) + ((y + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
    AntitoneOn (fun y : ℝ => perronEnvelope r ((x : ℂ) + (y : ℂ) * Complex.I))
      (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
  refine ⟨perronEnvelope_even_y r x, perronEnvelope_periodic_y r x, ?_⟩
  -- Polarization: for any `y₀ ∈ (0, π/4)` and `t ∈ [0, π/4]`, `V_r(x + i(y₀ + t)) ≤ V_r(x + i(y₀ - t))`.
  have hpolar : ∀ y₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      perronEnvelope r ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) ≤
        perronEnvelope r ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) := by
    intro y₀ hy₀ t ht
    let refl : ℂ → ℂ := fun z => starRingEnd ℂ z + (2 * y₀ : ℂ) * Complex.I
    let V : ℂ → ℝ := perronEnvelope r
    let Vrefl : ℂ → ℝ := fun z => V (refl z)
    have hV_sub : IsSubharmonic V := perronEnvelope_isSubharmonic r
    have hVrefl_sub : IsSubharmonic Vrefl :=
      isSubharmonic_conj (isSubharmonic_translate hV_sub ((2 * y₀ : ℂ) * Complex.I))
    have hmax_sub : IsSubharmonic (fun z => max (V z) (Vrefl z)) :=
      isSubharmonic_max hV_sub hVrefl_sub
    let p : ℝ := Real.pi / 2
    have hp : 0 < p := by positivity
    let yMod : ℂ → ℝ := fun z => z.im - p * ↑⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
    let Vtilde : ℂ → ℝ := fun z => if yMod z ≤ y₀ then max (V z) (Vrefl z) else V z
    -- Basic properties of `yMod z`
    have hyMod_mem : ∀ z : ℂ, yMod z ∈ Set.Ico (y₀ - Real.pi / 4) (y₀ + Real.pi / 4) := by
      intro z
      have h1 := Int.floor_le ((z.im - (y₀ - Real.pi / 4)) / p)
      have h2 := Int.lt_floor_add_one ((z.im - (y₀ - Real.pi / 4)) / p)
      have hm1 := mul_le_mul_of_nonneg_left h1 hp.le
      have hm2 := mul_lt_mul_of_pos_left h2 hp
      rw [mul_div_cancel₀ _ hp.ne'] at hm1 hm2
      constructor
      · unfold yMod; linarith
      · unfold yMod p at *; linarith
    -- `Vrefl z = V (x + i(2 y₀ - y'))` where `y' = yMod z`
    have hV_eq_yMod : ∀ z : ℂ, V z = V ((z.re : ℂ) + (yMod z : ℂ) * Complex.I) := by
      intro z
      set k : ℤ := ⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
      have hz : z = (z.re : ℂ) + ((yMod z + (k : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [yMod, p, k] <;> ring
      conv_lhs => rw [hz]
      exact perronEnvelope_periodic_int_y r z.re (yMod z) k
    have hVrefl_eq_yMod : ∀ z : ℂ, Vrefl z = V ((z.re : ℂ) + ((2 * y₀ - yMod z : ℝ) : ℂ) * Complex.I) := by
      intro z
      set k : ℤ := ⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
      have hz : refl z = (z.re : ℂ) + (((2 * y₀ - yMod z) + ((-k : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [refl]
        · simp [refl, yMod, p, k]; ring
      unfold Vrefl
      rw [hz]
      exact perronEnvelope_periodic_int_y r z.re (2 * y₀ - yMod z) (-k)
    -- On both seams (`yMod z = y₀` or `yMod z = y₀ - π/4`), `Vrefl z = V z`!
    have hseam : ∀ z : ℂ, (yMod z = y₀ ∨ yMod z = y₀ - Real.pi / 4) → Vrefl z = V z := by
      intro z h
      rw [hVrefl_eq_yMod z, hV_eq_yMod z]
      rcases h with h1 | h2
      · rw [h1]; congr 2; push_cast; ring
      · rw [h2]
        have hper := perronEnvelope_periodic_y r z.re (y₀ - Real.pi / 4)
        have heq : (y₀ - Real.pi / 4) + Real.pi / 2 = 2 * y₀ - (y₀ - Real.pi / 4) := by ring
        rw [heq] at hper
        exact hper
    -- `Vtilde ≤ obstacle r` everywhere
    have hVtilde_le_O : ∀ z : ℂ, Vtilde z ≤ obstacle r z := by
      intro z
      unfold Vtilde
      split_ifs with hle
      · apply max_le (perronEnvelope_le_obstacle r z)
        have hmem := hyMod_mem z
        set s : ℝ := y₀ - yMod z
        have hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨by linarith, by linarith [hmem.1]⟩
        have h1 : Vrefl z ≤ obstacle r ((z.re : ℂ) + ((y₀ + s : ℝ) : ℂ) * Complex.I) := by
          rw [hVrefl_eq_yMod z]
          have heq : 2 * y₀ - yMod z = y₀ + s := by unfold s; ring
          rw [heq]
          exact perronEnvelope_le_obstacle r _
        have h2 : obstacle r ((z.re : ℂ) + ((y₀ + s : ℝ) : ℂ) * Complex.I) ≤
            obstacle r ((z.re : ℂ) + ((y₀ - s : ℝ) : ℂ) * Complex.I) :=
          obstacle_polar_ineq r z.re y₀ s hy₀ hs
        have h3 : obstacle r ((z.re : ℂ) + ((y₀ - s : ℝ) : ℂ) * Complex.I) = obstacle r z := by
          have heq : y₀ - s = yMod z := by unfold s; ring
          rw [heq]
          -- Periodicity of `obstacle r` in `y`
          set k : ℤ := ⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
          have hper_int : ∀ m : ℤ, obstacle r ((z.re : ℂ) + ((yMod z + (m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
              obstacle r ((z.re : ℂ) + (yMod z : ℂ) * Complex.I) := by
            intro m
            induction m using Int.induction_on with
            | zero => simp
            | succ n ih =>
              have h' : yMod z + ((n + 1 : ℤ) : ℝ) * (Real.pi / 2) =
                  (yMod z + ((n : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
              rw [h', obstacle_periodic_y, ih]
            | pred n ih =>
              have hstep := obstacle_periodic_y r z.re (yMod z + ((-n - 1 : ℤ) : ℝ) * (Real.pi / 2))
              have h' : yMod z + ((-n - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
                  yMod z + ((-n : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
              rw [h'] at hstep
              rw [← hstep, ih]
          have hz : z = (z.re : ℂ) + ((yMod z + (k : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [yMod, p, k] <;> ring
          conv_rhs => rw [hz]
          exact (hper_int k).symm
        linarith
      · exact perronEnvelope_le_obstacle r z
    -- `V ≤ Vtilde ≤ max(V, Vrefl)` everywhere
    have hV_le_Vtilde : ∀ z : ℂ, V z ≤ Vtilde z := by
      intro z; unfold Vtilde; split_ifs; exact le_max_left _ _; exact le_refl _
    have hVtilde_le_max : ∀ z : ℂ, Vtilde z ≤ max (V z) (Vrefl z) := by
      intro z; unfold Vtilde; split_ifs; exact le_refl _; exact le_max_left _ _
    -- `Vtilde` is upper semicontinuous everywhere
    have hVtilde_usc : UpperSemicontinuous Vtilde := by
      intro z b hb
      have hmem := hyMod_mem z
      by_cases hseam_z : yMod z = y₀ ∨ yMod z = y₀ - Real.pi / 4
      · -- On a seam, `Vtilde z = max (V z) (Vrefl z)`!
        have hval : max (V z) (Vrefl z) = Vtilde z := by
          rw [hseam z hseam_z, max_self]
          unfold Vtilde
          split_ifs
          · rw [hseam z hseam_z, max_self]
          · rfl
        have hev := hmax_sub.1 z b (by linarith)
        filter_upwards [hev] with w hw
        exact lt_of_le_of_lt (hVtilde_le_max w) hw
      · push Not at hseam_z
        rcases hseam_z with ⟨hne1, hne2⟩
        set k : ℤ := ⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
        by_cases hlt : yMod z < y₀
        · -- Strictly in `(y₀ - π/4, y₀)`: `Vtilde = max(V, Vrefl)` on a neighborhood of `z`
          have hopen : ∀ᶠ w in nhds z, yMod w ≤ y₀ := by
            have h1 : y₀ - Real.pi / 4 < z.im - p * ↑k := lt_of_le_of_ne hmem.1 (Ne.symm hne2)
            have h2 : z.im - p * ↑k < y₀ := hlt
            have hcont : Continuous (fun w : ℂ => w.im - p * ↑k) :=
              Complex.continuous_im.sub continuous_const
            have hU := (hcont.continuousAt (x := z)).eventually (Ioo_mem_nhds h1 h2)
            filter_upwards [hU] with w ⟨hw1, hw2⟩
            have hfl : ⌊(w.im - (y₀ - Real.pi / 4)) / p⌋ = k := by
              rw [Int.floor_eq_iff]
              constructor
              · rw [le_div_iff₀ hp]; linarith
              · rw [div_lt_iff₀ hp]; unfold p at *; linarith [Real.pi_pos]
            unfold yMod
            rw [hfl]
            exact hw2.le
          have hval : Vtilde z = max (V z) (Vrefl z) := by unfold Vtilde; rw [if_pos hlt.le]
          filter_upwards [hopen, hmax_sub.1 z b (by linarith)] with w hw1 hw2
          unfold Vtilde; rw [if_pos hw1]; exact hw2
        · -- Strictly in `(y₀, y₀ + π/4)`: `Vtilde = V` on a neighborhood of `z`
          have hgt : y₀ < yMod z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne1)
          have hopen : ∀ᶠ w in nhds z, ¬ (yMod w ≤ y₀) := by
            have h1 : y₀ < z.im - p * ↑k := hgt
            have h2 : z.im - p * ↑k < y₀ + Real.pi / 4 := hmem.2
            have hcont : Continuous (fun w : ℂ => w.im - p * ↑k) :=
              Complex.continuous_im.sub continuous_const
            have hU := (hcont.continuousAt (x := z)).eventually (Ioo_mem_nhds h1 h2)
            filter_upwards [hU] with w ⟨hw1, hw2⟩
            have hfl : ⌊(w.im - (y₀ - Real.pi / 4)) / p⌋ = k := by
              rw [Int.floor_eq_iff]
              constructor
              · rw [le_div_iff₀ hp]; linarith [Real.pi_pos]
              · rw [div_lt_iff₀ hp]; unfold p at *; linarith
            unfold yMod
            rw [hfl]
            linarith
          have hval : Vtilde z = V z := by unfold Vtilde; rw [if_neg (not_le.mpr hgt)]
          filter_upwards [hopen, hV_sub.1 z b (by linarith)] with w hw1 hw2
          unfold Vtilde; rw [if_neg hw1]; exact hw2
    -- `Vtilde` is `CircleIntegrable` on every circle
    have hVtilde_int : ∀ z : ℂ, ∀ R : ℝ, 0 < R → CircleIntegrable Vtilde z R := fun z R _ =>
      circleIntegrable_of_usc_bounded hVtilde_usc
        (fun w => le_trans (const_le_perronEnvelope r w) (hV_le_Vtilde w))
        hVtilde_le_O z R
    -- `Vtilde` is locally subharmonic everywhere
    have hVtilde_loc : ∀ z : ℂ, ∃ ρ > 0, ∀ R ∈ Set.Ioo (0 : ℝ) ρ,
        Vtilde z ≤ Real.circleAverage Vtilde z R := by
      intro z
      have hmem := hyMod_mem z
      by_cases hseam_z : yMod z = y₀ ∨ yMod z = y₀ - Real.pi / 4
      · refine ⟨1, one_pos, fun R hR => ?_⟩
        have hval : Vtilde z = V z := by
          unfold Vtilde
          split_ifs
          · rw [hseam z hseam_z, max_self]
          · rfl
        rw [hval]
        exact le_trans (hV_sub.2 z R hR.1).2
          (circleAverage_mono_le (hV_sub.2 z R hR.1).1 (hVtilde_int z R hR.1)
            fun w _ => hV_le_Vtilde w)
      · push Not at hseam_z
        rcases hseam_z with ⟨hne1, hne2⟩
        set k : ℤ := ⌊(z.im - (y₀ - Real.pi / 4)) / p⌋
        by_cases hlt : yMod z < y₀
        · -- `Vtilde = max(V, Vrefl)` on a ball around `z`
          set ρ : ℝ := min (y₀ - yMod z) (yMod z - (y₀ - Real.pi / 4))
          have hρ : 0 < ρ := lt_min (by linarith) (by linarith [lt_of_le_of_ne hmem.1 (Ne.symm hne2)])
          refine ⟨ρ, hρ, fun R hR => ?_⟩
          have hval : Vtilde z = max (V z) (Vrefl z) := by unfold Vtilde; rw [if_pos hlt.le]
          rw [hval]
          refine le_trans (hmax_sub.2 z R hR.1).2
            (circleAverage_mono_le (hmax_sub.2 z R hR.1).1 (hVtilde_int z R hR.1)
              fun w hw => ?_)
          rw [Metric.mem_sphere, abs_of_pos hR.1, dist_eq_norm] at hw
          have him : |w.im - z.im| ≤ R := by
            have := Complex.abs_im_le_norm (w - z)
            simpa [Complex.sub_im, hw] using this
          have hw_lo : y₀ - Real.pi / 4 < w.im - p * ↑k := by
            have h1 := min_le_right (y₀ - yMod z) (yMod z - (y₀ - Real.pi / 4))
            unfold yMod at h1; linarith [(abs_le.mp him).1, hR.2]
          have hw_hi : w.im - p * ↑k < y₀ := by
            have h1 := min_le_left (y₀ - yMod z) (yMod z - (y₀ - Real.pi / 4))
            unfold yMod at h1; linarith [(abs_le.mp him).2, hR.2]
          have hfl : ⌊(w.im - (y₀ - Real.pi / 4)) / p⌋ = k := by
            rw [Int.floor_eq_iff]
            constructor
            · rw [le_div_iff₀ hp]; linarith
            · rw [div_lt_iff₀ hp]; unfold p at *; linarith [Real.pi_pos]
          have hyw : yMod w ≤ y₀ := by unfold yMod; rw [hfl]; exact hw_hi.le
          unfold Vtilde; rw [if_pos hyw]
        · -- `Vtilde = V` at `z` and `Vtilde ≥ V` everywhere!
          refine ⟨1, one_pos, fun R hR => ?_⟩
          have hgt : y₀ < yMod z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne1)
          have hval : Vtilde z = V z := by unfold Vtilde; rw [if_neg (not_le.mpr hgt)]
          rw [hval]
          exact le_trans (hV_sub.2 z R hR.1).2
            (circleAverage_mono_le (hV_sub.2 z R hR.1).1 (hVtilde_int z R hR.1)
              fun w _ => hV_le_Vtilde w)
    have hVtilde_sub : IsSubharmonic Vtilde :=
      isSubharmonic_of_local hVtilde_usc hVtilde_int hVtilde_loc
    have hle_V := le_perronEnvelope hVtilde_sub hVtilde_le_O ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I)
    -- Evaluate `Vtilde` at `z = x + i(y₀ - t)`: since `y₀ - t ∈ [y₀ - π/4, y₀]`, `yMod z = y₀ - t ≤ y₀`!
    have hfl_z : ⌊(((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I).im - (y₀ - Real.pi / 4)) / p⌋ = 0 := by
      rw [Int.floor_eq_iff]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, mul_one, zero_add, Int.cast_zero]
      constructor
      · exact div_nonneg (by linarith [ht.2]) hp.le
      · rw [div_lt_one hp]; unfold p; linarith [ht.1, Real.pi_pos]
    have hyMod_z : yMod ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) = y₀ - t := by
      unfold yMod
      rw [hfl_z]
      simp
    have hVtilde_z : Vtilde ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) =
        max (V ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I))
          (Vrefl ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I)) := by
      unfold Vtilde
      rw [if_pos (by rw [hyMod_z]; linarith [ht.1])]
    have hrefl_z : refl ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) =
        (x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [refl] <;> ring
    rw [hVtilde_z, show Vrefl ((x : ℂ) + ((y₀ - t : ℝ) : ℂ) * Complex.I) =
      V ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) by unfold Vrefl; rw [hrefl_z]] at hle_V
    exact le_trans (le_max_right _ _) hle_V
  -- Deduce `AntitoneOn` on `[0, π/4]`
  intro y₁ hy₁ y₂ hy₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · set y₀ : ℝ := (y₁ + y₂) / 2
    set t : ℝ := (y₂ - y₁) / 2
    have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) :=
      ⟨by unfold y₀; linarith [hy₁.1], by unfold y₀; linarith [hy₂.2]⟩
    have ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 4) :=
      ⟨by unfold t; linarith, by unfold t; linarith [hy₁.1, hy₂.2]⟩
    have h := hpolar y₀ hy₀ t ht
    have h1 : y₀ + t = y₂ := by unfold y₀ t; ring
    have h2 : y₀ - t = y₁ := by unfold y₀ t; ring
    rw [h1, h2] at h
    exact h

/-- **Entire-function Perron bound:** If `H : ℂ → ℂ` is entire and `‖H z‖ ≤ exp(n * O_r(z))`
for all `z ∈ ℂ` (with `n > 0`), then `‖H z‖ ≤ exp(n * V_r(z))` for all `z ∈ ℂ`. -/
theorem entire_norm_le_exp_perronEnvelope {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {n : ℝ} (hn : 0 < n) {r : ℝ}
    (hbd : ∀ z : ℂ, ‖H z‖ ≤ Real.exp (n * obstacle r z)) :
    ∀ z : ℂ, ‖H z‖ ≤ Real.exp (n * perronEnvelope r z) := by
  intro z
  by_cases hHz : H z = 0
  · rw [hHz, norm_zero]
    exact (Real.exp_pos _).le
  · -- Define `u(w) = max (n⁻¹ * Real.log ‖H w‖) (min 0 (r - (1/2) * Real.log 2))`
    let c₀ : ℝ := min 0 (r - (1 / 2 : ℝ) * Real.log 2)
    let u : ℂ → ℝ := fun w => if H w = 0 then c₀ else max (n⁻¹ * Real.log ‖H w‖) c₀
    have hu_cont : Continuous u := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hHw : H w = 0
      · -- Near a zero `H w = 0`, `‖H ζ‖ < exp(n * c₀)` so `u ζ = c₀` identically!
        have hev : ∀ᶠ ζ in nhds w, ‖H ζ‖ < Real.exp (n * c₀) := by
          have hc := (hH.continuous.norm).continuousAt (x := w)
          have h0 : ‖H w‖ < Real.exp (n * c₀) := by rw [hHw, norm_zero]; exact Real.exp_pos _
          exact hc.eventually (Iio_mem_nhds h0)
        have heq : u =ᶠ[nhds w] fun _ => c₀ := by
          filter_upwards [hev] with ζ hζ
          unfold u
          split_ifs with h0
          · rfl
          · apply max_eq_right
            have hpos : 0 < ‖H ζ‖ := norm_pos_iff.mpr h0
            have hlog : Real.log ‖H ζ‖ < n * c₀ := (Real.log_lt_iff_lt_exp hpos).mpr hζ
            rw [inv_mul_le_iff₀ hn]
            linarith
        exact continuousAt_const.congr heq.symm
      · -- Away from zeros, `u ζ = max (n⁻¹ * Real.log ‖H ζ‖) c₀` on a neighborhood!
        have hev : ∀ᶠ ζ in nhds w, H ζ ≠ 0 :=
          (hH.continuous.continuousAt (x := w)).eventually (isOpen_ne.mem_nhds hHw)
        have heq : u =ᶠ[nhds w] fun ζ => max (n⁻¹ * Real.log ‖H ζ‖) c₀ := by
          filter_upwards [hev] with ζ hζ
          unfold u; rw [if_neg hζ]
        have hc : ContinuousAt (fun ζ => max (n⁻¹ * Real.log ‖H ζ‖) c₀) w := by
          refine ContinuousAt.sup ?_ continuousAt_const
          exact continuousAt_const.mul ((hH.continuous.norm.continuousAt (x := w)).log (norm_ne_zero_iff.mpr hHw))
        exact hc.congr heq.symm
    have hu_le_O : ∀ w : ℂ, u w ≤ obstacle r w := by
      intro w
      unfold u
      split_ifs with h0
      · exact obstacle_ge_const r w
      · apply max_le _ (obstacle_ge_const r w)
        have hpos : 0 < ‖H w‖ := norm_pos_iff.mpr h0
        have hlog : Real.log ‖H w‖ ≤ n * obstacle r w := (Real.log_le_iff_le_exp hpos).mpr (hbd w)
        rw [inv_mul_le_iff₀ hn]
        exact hlog
    have hu_loc : ∀ w : ℂ, ∃ ρ > 0, ∀ R ∈ Set.Ioo (0 : ℝ) ρ, u w ≤ Real.circleAverage u w R := by
      intro w
      by_cases hHw : H w = 0
      · refine ⟨1, one_pos, fun R hR => ?_⟩
        have hval : u w = c₀ := by unfold u; rw [if_pos hHw]
        rw [hval]
        have hge : ∀ ζ ∈ Metric.sphere w |R|, c₀ ≤ u ζ := by
          intro ζ _
          unfold u; split_ifs; exact le_refl _; exact le_max_right _ _
        have hmono := circleAverage_mono_le (circleIntegrable_const c₀ w R)
          (hu_cont.continuousOn.circleIntegrable hR.1.le) hge
        simpa [Real.circleAverage_const] using hmono
      · -- Choose `ρ > 0` such that `H ζ ≠ 0` on `closedBall w ρ`
        have hev : ∀ᶠ ζ in nhds w, H ζ ≠ 0 :=
          (hH.continuous.continuousAt (x := w)).eventually (isOpen_ne.mem_nhds hHw)
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hev
        refine ⟨ρ, hρ, fun R hR => ?_⟩
        have hne_cl : ∀ ζ ∈ Metric.closedBall w |R|, H ζ ≠ 0 := by
          intro ζ hζ
          rw [abs_of_pos hR.1] at hζ
          exact hball (Metric.closedBall_subset_ball hR.2 hζ)
        have han : AnalyticOnNhd ℂ H (Metric.closedBall w |R|) :=
          fun ζ _ => hH.analyticAt ζ
        have havg_log : Real.circleAverage (fun ζ => Real.log ‖H ζ‖) w R = Real.log ‖H w‖ :=
          han.circleAverage_log_norm_of_ne_zero hne_cl
        have hval : u w = max (n⁻¹ * Real.log ‖H w‖) c₀ := by unfold u; rw [if_neg hHw]
        rw [hval]
        apply max_le
        · have hint_log : CircleIntegrable (fun ζ => n⁻¹ * Real.log ‖H ζ‖) w R := by
            have hc : ContinuousOn (fun ζ => n⁻¹ * Real.log ‖H ζ‖) (Metric.sphere w R) := by
              refine continuousOn_const.mul (ContinuousOn.log hH.continuous.norm.continuousOn ?_)
              intro ζ hζ
              rw [← abs_of_pos hR.1] at hζ
              exact norm_ne_zero_iff.mpr (hne_cl ζ (Metric.sphere_subset_closedBall hζ))
            exact hc.circleIntegrable hR.1.le
          have hle_sph : ∀ ζ ∈ Metric.sphere w |R|, n⁻¹ * Real.log ‖H ζ‖ ≤ u ζ := by
            intro ζ hζ
            have hne := hne_cl ζ (Metric.sphere_subset_closedBall hζ)
            unfold u; rw [if_neg hne]; exact le_max_left _ _
          have hmono := circleAverage_mono_le hint_log (hu_cont.continuousOn.circleIntegrable hR.1.le) hle_sph
          rw [circleAverage_const_mul, havg_log] at hmono
          exact hmono
        · have hge : ∀ ζ ∈ Metric.sphere w |R|, c₀ ≤ u ζ := by
            intro ζ _; unfold u; split_ifs; exact le_refl _; exact le_max_right _ _
          have hmono := circleAverage_mono_le (circleIntegrable_const c₀ w R)
            (hu_cont.continuousOn.circleIntegrable hR.1.le) hge
          simpa [Real.circleAverage_const] using hmono
    have hu_sub : IsSubharmonic u :=
      isSubharmonic_of_local hu_cont.upperSemicontinuous
        (fun w R hR => hu_cont.continuousOn.circleIntegrable hR.le) hu_loc
    have hle := le_perronEnvelope hu_sub hu_le_O z
    have h1 : n⁻¹ * Real.log ‖H z‖ ≤ u z := by unfold u; rw [if_neg hHz]; exact le_max_left _ _
    have h2 : n⁻¹ * Real.log ‖H z‖ ≤ perronEnvelope r z := le_trans h1 hle
    have h3 : Real.log ‖H z‖ ≤ n * perronEnvelope r z := (inv_mul_le_iff₀ hn).mp h2
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hHz)).mp h3

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
