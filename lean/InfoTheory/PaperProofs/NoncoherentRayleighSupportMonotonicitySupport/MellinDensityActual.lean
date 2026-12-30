import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MellinPlancherelActual
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MellinCardinality
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SharpHighSNRCapacity

/-!
# Item 7 (Part B): Lemma 6 and Theorem 6 for the Actual Optimal Law

Closes the second half of Handover Item 7 for the actual optimal input law `opt.law P hP`:
- **Localized test function `phiT`, `triKernel`, `g0Hat`, `etaHat`:**
  Exact Fourier representation of `e^{-v/2} φ_T(v)` (`φ_T(v) = e^{-v²/2} sinc²(T v / 2)`),
  the `cosh`-weighted test energy bound `≤ fourierTestConstC0 * exp(π T)`, and the integral
  bound `∫ φ_T(v) dv ≤ 2 π / T`.
- **Lemma 6 (`localized_fourier_test_bound_actual`):**
  Uniform localized Fourier test bound
  `|∑ i, p_i φ_T(-log r_i - u) - c ∫_{-∞}^U φ_T(x - u) dx| ≤ C₂ √c exp((π T - u) / 2)`
  for the actual optimal law `opt.law P hP`.
- **Theorem 6 (`theorem_6_actual`):**
  Atom mass bound (38) on `(α L, β L)`, Gaussian smoothing on `[α L + √L, β L - √L]`,
  local support density lower bound (35) on `(s L, q L)` for all `0 ≤ s < q ≤ 1`, and global
  quadratic-log cardinality lower bound (36): `liminf K*(P) / log²(1 + P) ≥ 1 / (4 π²)`.
-/

open Filter MeasureTheory Set Complex
open scoped Topology BigOperators Real

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Localized Test Function `φ_T`, Triangle Kernel, and Fourier Representation -/

private lemma integrable_finset_sum_c {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_c s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The unnormalized cardinal sine `sinc(z) = sin(z) / z` with `sinc(0) = 1`. -/
noncomputable def sincFn (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.sin z / z

lemma measurable_sincFn : Measurable sincFn := by
  unfold sincFn
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The nonnegative localized test function `φ_T(v) = exp(-v² / 2) * sinc(T v / 2)²`. -/
noncomputable def phiT (T v : ℝ) : ℝ :=
  Real.exp (-v ^ 2 / 2) * sincFn (T * v / 2) ^ 2

lemma measurable_phiT (T : ℝ) : Measurable (phiT T) := by
  unfold phiT
  exact (by fun_prop : Measurable (fun v : ℝ => Real.exp (-v ^ 2 / 2))).mul
    ((measurable_sincFn.comp (by fun_prop)).pow_const 2)

/-- The triangle probability density on `[-T, T]`: `k_T(ω) = (1 / T) * max(1 - |ω| / T, 0)`. -/
noncomputable def triKernel (T ω : ℝ) : ℝ :=
  (1 / T) * max (1 - |ω| / T) 0

/-- The Fourier transform of `g₀(v) = exp(-v / 2 - v² / 2)`:
`g0Hat(ζ) = √(2 π) * exp(1/8 - ζ² / 2 + i ζ / 2)`. -/
noncomputable def g0Hat (ζ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.exp ((1 / 8 : ℂ) - (ζ : ℂ) ^ 2 / 2 + I * ζ / 2)

/-- The Fourier transform of `η_T(v) = exp(-v / 2) * φ_T(v)`:
`etaHat(T, ξ) = g0Hat(ξ)` for `T ≤ 0`, and `(g0Hat * k_T)(ξ)` for `T > 0`. -/
noncomputable def etaHat (T ξ : ℝ) : ℂ :=
  if T ≤ 0 then g0Hat ξ else ∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)

lemma sincFn_zero : sincFn 0 = 1 := by simp [sincFn]

lemma abs_sincFn_le_one (z : ℝ) : |sincFn z| ≤ 1 := by
  unfold sincFn
  split_ifs with hz
  · simp
  · rw [abs_div]
    exact (div_le_one (abs_pos.mpr hz)).mpr (Real.abs_sin_le_abs)

lemma phiT_nonneg (T v : ℝ) : 0 ≤ phiT T v :=
  mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

lemma phiT_zero_arg (T : ℝ) : phiT T 0 = 1 := by
  simp [phiT, sincFn_zero]

lemma phiT_zero_param (v : ℝ) : phiT 0 v = Real.exp (-v ^ 2 / 2) := by
  simp [phiT, sincFn_zero]

lemma phiT_le_exp (T v : ℝ) : phiT T v ≤ Real.exp (-v ^ 2 / 2) := by
  unfold phiT
  have h1 : sincFn (T * v / 2) ^ 2 ≤ 1 := by
    have := abs_sincFn_le_one (T * v / 2)
    nlinarith [sq_abs (sincFn (T * v / 2)), abs_nonneg (sincFn (T * v / 2))]
  simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)

lemma triKernel_nonneg {T : ℝ} (hT : 0 < T) (ω : ℝ) : 0 ≤ triKernel T ω :=
  mul_nonneg (one_div_nonneg.mpr hT.le) (le_max_right _ _)

lemma triKernel_le_inv {T : ℝ} (hT : 0 < T) (ω : ℝ) : triKernel T ω ≤ 1 / T := by
  unfold triKernel
  have h1 : max (1 - |ω| / T) 0 ≤ 1 := max_le (by linarith [div_nonneg (abs_nonneg ω) hT.le]) zero_le_one
  simpa using mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hT.le)

lemma continuous_triKernel (T : ℝ) : Continuous (triKernel T) := by
  unfold triKernel
  exact continuous_const.mul ((continuous_const.sub (continuous_abs.div_const T)).max continuous_const)

/-- `∫_{-T}^T triKernel T ω dω = 1` for `T > 0`. -/
lemma integral_triKernel {T : ℝ} (hT : 0 < T) :
    ∫ ω in Icc (-T) T, triKernel T ω = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsplit : ∫ ω in (-T)..T, triKernel T ω =
      (∫ ω in (-T)..0, triKernel T ω) + ∫ ω in (0 : ℝ)..T, triKernel T ω :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_triKernel T).intervalIntegrable _ _)
      ((continuous_triKernel T).intervalIntegrable _ _)).symm
  have hpos : ∫ ω in (0 : ℝ)..T, triKernel T ω = 1 / 2 := by
    have heq : ∀ ω ∈ uIcc (0 : ℝ) T, triKernel T ω = (1 / T) * (1 - ω / T) := fun ω hω => by
      rw [uIcc_of_le hT.le] at hω
      unfold triKernel
      rw [abs_of_nonneg hω.1, max_eq_left (sub_nonneg.mpr ((div_le_one hT).mpr hω.2))]
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ ω ∈ uIcc (0 : ℝ) T, HasDerivAt (fun x => (1 / T) * (x - x ^ 2 / (2 * T)))
        ((1 / T) * (1 - ω / T)) ω := fun ω _ => by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * T)) (1 - ω / T) ω := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * T)) (ω / T) ω := by
          have := (hasDerivAt_pow 2 ω).div_const (2 * T)
          convert this using 1; field_simp [hT.ne']; ring
        exact (hasDerivAt_id ω).sub hp
      exact h1.const_mul (1 / T)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    field_simp [hT.ne']; ring
  have hneg : ∫ ω in (-T)..0, triKernel T ω = 1 / 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun ω => triKernel T ω) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero] at hcomp
    have heven : ∀ ω, triKernel T (-ω) = triKernel T ω := fun ω => by simp [triKernel]
    simp_rw [heven] at hcomp
    rw [← hcomp, hpos]
  rw [hsplit, hneg, hpos]; norm_num

/-- Characteristic function of the triangle density:
`∫_{-T}^T exp(I * ω * v) * triKernel T ω dω = sincFn (T * v / 2) ^ 2` for `T > 0`. -/
lemma integral_cexp_triKernel {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ ω in Icc (-T) T, Complex.exp (I * ω * v) * (triKernel T ω : ℂ) =
      ((sincFn (T * v / 2) ^ 2 : ℝ) : ℂ) := by
  by_cases hv : v = 0
  · subst hv
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_div, sincFn_zero, one_pow, Complex.ofReal_one]
    have h : ∫ ω in Icc (-T) T, (triKernel T ω : ℂ) = ((∫ ω in Icc (-T) T, triKernel T ω : ℝ) : ℂ) :=
      integral_ofReal
    rw [h, integral_triKernel hT, Complex.ofReal_one]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hcont : Continuous (fun ω : ℝ => Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) :=
      (by fun_prop : Continuous _).mul (Complex.continuous_ofReal.comp (continuous_triKernel T))
    have hsplit : ∫ ω in (-T)..T, Complex.exp (I * ω * v) * (triKernel T ω : ℂ) =
        (∫ ω in (-T)..0, Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) +
        ∫ ω in (0 : ℝ)..T, Complex.exp (I * ω * v) * (triKernel T ω : ℂ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)).symm
    have hneg : ∫ ω in (-T)..0, Complex.exp (I * ω * v) * (triKernel T ω : ℂ) =
        ∫ ω in (0 : ℝ)..T, Complex.exp (-I * ω * v) * (triKernel T ω : ℂ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun ω : ℝ => Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) (a := (0 : ℝ)) (b := T)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun ω _ => ?_
      simp [triKernel]
    have hcont_neg : Continuous (fun ω : ℝ => Complex.exp (-I * ω * v) * (triKernel T ω : ℂ)) :=
      (by fun_prop : Continuous _).mul (Complex.continuous_ofReal.comp (continuous_triKernel T))
    rw [hsplit, hneg, ← intervalIntegral.integral_add
      (hcont_neg.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hcos : ∀ ω ∈ uIcc (0 : ℝ) T,
        Complex.exp (-I * ω * v) * (triKernel T ω : ℂ) + Complex.exp (I * ω * v) * (triKernel T ω : ℂ) =
          (((2 / T) * ((1 - ω / T) * Real.cos (ω * v)) : ℝ) : ℂ) := fun ω hω => by
      rw [uIcc_of_le hT.le] at hω
      have hk : triKernel T ω = (1 / T) * (1 - ω / T) := by
        unfold triKernel
        rw [abs_of_nonneg hω.1, max_eq_left (sub_nonneg.mpr ((div_le_one hT).mpr hω.2))]
      rw [hk, ← add_mul]
      have h2cos : Complex.exp (-I * ω * v) + Complex.exp (I * ω * v) = 2 * (Real.cos (ω * v) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : ((ω * v : ℝ) : ℂ) * I = I * ω * v := by push_cast; ring
        have h2 : -((ω * v : ℝ) : ℂ) * I = -I * ω * v := by push_cast; ring
        rw [h1, h2]; ring
      rw [h2cos]; push_cast; ring
    rw [intervalIntegral.integral_congr hcos, intervalIntegral.integral_ofReal]
    congr 1
    rw [intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun ω => (1 - ω / T) * Real.sin (ω * v) / v - Real.cos (ω * v) / (T * v ^ 2)
    have hF : ∀ ω ∈ uIcc (0 : ℝ) T, HasDerivAt F ((1 - ω / T) * Real.cos (ω * v)) ω := fun ω _ => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x / T) (-(1 / T)) ω :=
        ((hasDerivAt_id ω).div_const T).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * v)) (Real.cos (ω * v) * v) ω := by
        have h := (Real.hasDerivAt_sin (ω * v)).comp ω ((hasDerivAt_id ω).mul_const v)
        simpa only [Function.comp_def, id_eq, one_mul] using h
      have h3 : HasDerivAt (fun x : ℝ => Real.cos (x * v)) (-Real.sin (ω * v) * v) ω := by
        have h := (Real.hasDerivAt_cos (ω * v)).comp ω ((hasDerivAt_id ω).mul_const v)
        simpa only [Function.comp_def, id_eq, one_mul] using h
      have htot := ((h1.mul h2).div_const v).sub (h3.div_const (T * v ^ 2))
      convert htot using 1
      field_simp [hT.ne', hv]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]
    rw [div_self hT.ne', sub_self, zero_mul, zero_div, zero_sub, zero_div, sub_zero, zero_mul,
      Real.sin_zero, mul_zero, zero_div, Real.cos_zero, zero_sub, sub_neg_eq_add]
    have hcos_half : 1 - Real.cos (T * v) = 2 * Real.sin (T * v / 2) ^ 2 := by
      have h := Real.cos_two_mul' (T * v / 2)
      rw [show 2 * (T * v / 2) = T * v by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (T * v / 2)
      linarith
    have hTv_ne : T * v / 2 ≠ 0 := by positivity
    unfold sincFn
    rw [if_neg hTv_ne]
    calc (2 / T) * (-(Real.cos (T * v) / (T * v ^ 2)) + 1 / (T * v ^ 2))
        = (2 / T) * ((1 - Real.cos (T * v)) / (T * v ^ 2)) := by ring
      _ = (2 / T) * ((2 * Real.sin (T * v / 2) ^ 2) / (T * v ^ 2)) := by rw [hcos_half]
      _ = (Real.sin (T * v / 2) / (T * v / 2)) ^ 2 := by field_simp [hT.ne', hv]

/-- Exact Gaussian integral representation of `g₀(v) = exp(-v/2 - v²/2)`:
`(2 π)⁻¹ * ∫ ζ : ℝ, exp(I * ζ * v) * g0Hat ζ = exp(-v / 2 - v ^ 2 / 2)`. -/
lemma integral_cexp_g0Hat (v : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ζ : ℝ, Complex.exp (I * ζ * v) * g0Hat ζ =
      ((Real.exp (-v / 2 - v ^ 2 / 2) : ℝ) : ℂ) := by
  have heq : ∀ ζ : ℝ, Complex.exp (I * ζ * v) * g0Hat ζ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp ((-(1 / 2 : ℂ)) * (ζ : ℂ) ^ 2 + (I * (v + 1 / 2 : ℂ)) * ζ + (1 / 8 : ℂ)) := fun ζ => by
    unfold g0Hat
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  simp_rw [heq]
  rw [integral_const_mul]
  have hb : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  rw [integral_cexp_quadratic hb (I * (v + 1 / 2 : ℂ)) (1 / 8 : ℂ)]
  have hsqrt : (Real.pi / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [neg_neg, show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_eq_rpow]
  rw [hsqrt]
  have hprod : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne')
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((2 * Real.pi : ℝ) : ℂ)⁻¹, hprod, one_mul, Complex.ofReal_exp]
  congr 1
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast
  have h1 : (I * ((v : ℂ) + 1 / 2)) ^ 2 = -((v : ℂ) + 1 / 2) ^ 2 := by
    rw [mul_pow, hI2]; ring
  rw [h1]; ring

/-- `‖g0Hat ζ‖ ^ 2 = 2 * π * exp(1/4 - ζ²)`. -/
lemma norm_g0Hat_sq (ζ : ℝ) :
    ‖g0Hat ζ‖ ^ 2 = (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) := by
  unfold g0Hat
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
    mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  have hsq : ((ζ : ℂ) ^ 2).re = ζ ^ 2 := by simp [sq]
  simp [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, hsq]
  ring

/-- `∫ v : ℝ, phiT T v ≤ 2 * π / T` for `T > 0` (via Fubini with `triKernel`). -/
lemma integral_phiT_le {T : ℝ} (hT : 0 < T) :
    Integrable (phiT T) ∧ ∫ v : ℝ, phiT T v ≤ 2 * Real.pi / T := by
  have hint : Integrable (phiT T) := by
    have hdom : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine hdom.mono' (measurable_phiT T).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (phiT_nonneg T v)]
    exact (phiT_le_exp T v).trans_eq (by congr 1; ring)
  refine ⟨hint, ?_⟩
  -- Use Fubini on ∫ v, exp(-v²/2) * ∫_{-T}^T exp(I ω v) triKernel T ω dω
  have hFub : Integrable (Function.uncurry fun (v : ℝ) (ω : ℝ) =>
      ((Real.exp (-v ^ 2 / 2) : ℝ) : ℂ) * (Complex.exp (I * ω * v) * (triKernel T ω : ℂ)))
      (volume.prod (volume.restrict (Icc (-T) T))) := by
    have h1 : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have h2 : IntegrableOn (fun ω : ℝ => (1 / T : ℝ)) (Icc (-T) T) :=
      integrableOn_const (by simp [Real.volume_Icc])
    refine (h1.mul_prod h2).mono' (by unfold triKernel; fun_prop : Measurable _).aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Icc (-T) T))), p.2 ∈ Icc (-T) T := by
      have hv : (volume : Measure ℝ) = volume.restrict Set.univ := Measure.restrict_univ.symm
      rw [hv, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with p hp; exact hp.2
    filter_upwards [hae] with p hp
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (triKernel_nonneg hT p.2),
      Complex.norm_exp]
    have hre : (I * (p.2 : ℂ) * (p.1 : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
    rw [show -p.1 ^ 2 / 2 = -(1 / 2 : ℝ) * p.1 ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (triKernel_le_inv hT p.2) (Real.exp_nonneg _)
  have hC_eq : ((∫ v : ℝ, phiT T v : ℝ) : ℂ) =
      ∫ ω in Icc (-T) T, ((triKernel T ω * Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) : ℝ) : ℂ) := by
    have hlift : ((∫ v : ℝ, phiT T v : ℝ) : ℂ) = ∫ v : ℝ, ((phiT T v : ℝ) : ℂ) := integral_ofReal.symm
    rw [hlift]
    have hinner : ∀ v : ℝ, ((phiT T v : ℝ) : ℂ) =
        ∫ ω in Icc (-T) T, ((Real.exp (-v ^ 2 / 2) : ℝ) : ℂ) * (Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) := fun v => by
      rw [integral_const_mul, integral_cexp_triKernel hT v]; unfold phiT; push_cast; rfl
    simp_rw [hinner]
    rw [integral_integral_swap hFub]
    refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
    have hpull : ∫ v : ℝ, ((Real.exp (-v ^ 2 / 2) : ℝ) : ℂ) * (Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) =
        (triKernel T ω : ℂ) * ∫ v : ℝ, Complex.exp ((-(1 / 2 : ℂ)) * (v : ℂ) ^ 2 + (I * ω) * v + 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [Complex.ofReal_exp]
      calc Complex.exp ((-v ^ 2 / 2 : ℝ) : ℂ) * (Complex.exp (I * ω * v) * (triKernel T ω : ℂ))
          = (triKernel T ω : ℂ) * (Complex.exp ((-v ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (I * ω * v)) := by ring
        _ = (triKernel T ω : ℂ) * Complex.exp ((-(1 / 2 : ℂ)) * (v : ℂ) ^ 2 + (I * ω) * v + 0) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hpull, integral_cexp_quadratic (by norm_num : (-(1 / 2 : ℂ)).re < 0) (I * ω) 0]
    have hsqrt : (Real.pi / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [neg_neg, show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_eq_rpow]
    have hexp : Complex.exp (0 - (I * (ω : ℂ)) ^ 2 / (4 * -(1 / 2 : ℂ))) = ((Real.exp (-ω ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [hsqrt, hexp]; push_cast; ring
  have hreal_eq : ∫ v : ℝ, phiT T v =
      ∫ ω in Icc (-T) T, triKernel T ω * Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) := by
    have hlift2 : ∫ ω in Icc (-T) T, ((triKernel T ω * Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) : ℝ) : ℂ) =
        ((∫ ω in Icc (-T) T, triKernel T ω * Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hlift2] at hC_eq
    exact Complex.ofReal_injective hC_eq
  rw [hreal_eq]
  have hdom : Integrable (fun ω : ℝ => (1 / T) * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * ω ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hle1 : ∫ ω in Icc (-T) T, triKernel T ω * Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) ≤
      ∫ ω in Icc (-T) T, (1 / T) * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) := by
    refine setIntegral_mono_on ?_ hdom.integrableOn measurableSet_Icc fun ω _ => ?_
    · exact (by unfold triKernel; fun_prop : Continuous _).integrableOn_Icc
    · rw [show -ω ^ 2 / 2 = -(1 / 2 : ℝ) * ω ^ 2 by ring]
      gcongr; exact triKernel_le_inv hT ω
  have hle2 : ∫ ω in Icc (-T) T, (1 / T) * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) ≤
      ∫ ω : ℝ, (1 / T) * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) :=
    setIntegral_le_integral hdom (Eventually.of_forall fun _ => by positivity)
  have hval : ∫ ω : ℝ, (1 / T) * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) = 2 * Real.pi / T := by
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, mul_assoc, Real.mul_self_sqrt (by positivity)]
    ring
  linarith

/-- Exact Fourier representation of `η_T(v) = exp(-v / 2) * phiT T v` for all `T ≥ 0` and `v : ℝ`. -/
lemma integral_cexp_etaHat {T : ℝ} (hT : 0 ≤ T) (v : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, Complex.exp (I * ξ * v) * etaHat T ξ =
      ((Real.exp (-v / 2) * phiT T v : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp only [etaHat, le_refl, ↓reduceIte, phiT_zero_param]
    rw [integral_cexp_g0Hat v, ← Real.exp_add]
    congr 2; ring
  · have hnot : ¬ T ≤ 0 := not_le.mpr hTpos
    simp only [etaHat, hnot, ↓reduceIte]
    have hFub : Integrable (Function.uncurry fun (ξ : ℝ) (ω : ℝ) =>
        Complex.exp (I * ξ * v) * (g0Hat (ξ - ω) * (triKernel T ω : ℂ)))
        (volume.prod (volume.restrict (Icc (-T) T))) := by
      -- Bound norm by √(2π) e^{1/8} e^{-(ξ-ω)²/2} * (1/T) ≤ C e^{-(ξ²/4 - T²/2)}!
      have h1 : Integrable (fun ξ : ℝ =>
          Real.sqrt (2 * Real.pi) * Real.exp (1 / 8 + T ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) :=
        (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
      have h2 : IntegrableOn (fun _ : ℝ => (1 / T : ℝ)) (Icc (-T) T) :=
        integrableOn_const (by simp [Real.volume_Icc])
      refine (h1.mul_prod h2).mono' (by unfold g0Hat triKernel; fun_prop : Measurable _).aestronglyMeasurable ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Icc (-T) T))), p.2 ∈ Icc (-T) T := by
        have hv : (volume : Measure ℝ) = volume.restrict Set.univ := Measure.restrict_univ.symm
        rw [hv, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with p hp; exact hp.2
      filter_upwards [hae] with p hp
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (triKernel_nonneg hTpos p.2)]
      have hre : (I * (p.1 : ℂ) * (v : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
      have hg : ‖g0Hat (p.1 - p.2)‖ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 8 - (p.1 - p.2) ^ 2 / 2) := by
        unfold g0Hat
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
        congr 2
        have hsq : (((p.1 : ℂ) - (p.2 : ℂ)) ^ 2).re = (p.1 - p.2) ^ 2 := by
          rw [← Complex.ofReal_sub]; simp [sq]
        simp [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, hsq]
      rw [hg]
      have hsq : p.1 ^ 2 / 4 - T ^ 2 / 2 ≤ (p.1 - p.2) ^ 2 / 2 := by
        have hω : p.2 ^ 2 ≤ T ^ 2 := by nlinarith [hp.1, hp.2]
        nlinarith [sq_nonneg (p.1 - 2 * p.2)]
      have hexp : Real.exp (1 / 8 - (p.1 - p.2) ^ 2 / 2) ≤
          Real.exp (1 / 8 + T ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have htri_nn : 0 ≤ triKernel T p.2 := triKernel_nonneg hTpos p.2
      calc Real.sqrt (2 * Real.pi) * Real.exp (1 / 8 - (p.1 - p.2) ^ 2 / 2) * triKernel T p.2
          ≤ Real.sqrt (2 * Real.pi) * (Real.exp (1 / 8 + T ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2)) * (1 / T) := by
            gcongr; exact triKernel_le_inv hTpos p.2
        _ = _ := by ring
    have heq_in : ∀ ξ : ℝ, Complex.exp (I * ξ * v) * ∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ) =
        ∫ ω in Icc (-T) T, Complex.exp (I * ξ * v) * (g0Hat (ξ - ω) * (triKernel T ω : ℂ)) := fun ξ =>
      (integral_const_mul _ _).symm
    simp_rw [heq_in]
    rw [integral_integral_swap hFub, ← integral_const_mul]
    have hshift : ∀ ω ∈ Icc (-T) T,
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, Complex.exp (I * ξ * v) * (g0Hat (ξ - ω) * (triKernel T ω : ℂ)) =
          ((Real.exp (-v / 2 - v ^ 2 / 2) : ℝ) : ℂ) * (Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) := fun ω _ => by
      have hsub := integral_add_right_eq_self (μ := volume) (fun ζ : ℝ =>
        Complex.exp (I * (ζ + ω : ℝ) * v) * (g0Hat ζ * (triKernel T ω : ℂ))) (-ω)
      have hrew : (fun ξ : ℝ => Complex.exp (I * ξ * v) * (g0Hat (ξ - ω) * (triKernel T ω : ℂ))) =
          fun ξ => Complex.exp (I * (ξ + -ω + ω : ℝ) * v) * (g0Hat (ξ + -ω) * (triKernel T ω : ℂ)) := by
        ext ξ; simp [sub_eq_add_neg]
      rw [hrew, hsub]
      have hpull : ∫ ζ : ℝ, Complex.exp (I * (ζ + ω : ℝ) * v) * (g0Hat ζ * (triKernel T ω : ℂ)) =
          (Complex.exp (I * ω * v) * (triKernel T ω : ℂ)) * ∫ ζ : ℝ, Complex.exp (I * ζ * v) * g0Hat ζ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        dsimp only
        have hexp : Complex.exp (I * (ζ + ω : ℝ) * v) = Complex.exp (I * ζ * v) * Complex.exp (I * ω * v) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hpull, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc, integral_cexp_g0Hat v]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hshift, integral_const_mul, integral_cexp_triKernel hTpos v]
    unfold phiT; rw [← Complex.ofReal_mul]; congr 1
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

lemma measurable_etaHat (T : ℝ) : Measurable (etaHat T) := by
  unfold etaHat; split_ifs
  · unfold g0Hat; fun_prop
  · exact (StronglyMeasurable.integral_prod_right
      ((by unfold g0Hat triKernel; fun_prop : Measurable _).stronglyMeasurable)).measurable

private lemma etaHat_jensen {T : ℝ} (hTpos : 0 < T) (ξ : ℝ) :
    ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 ≤
      ∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω := by
  have h1 : ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ≤
      ∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ * triKernel T ω := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (triKernel_nonneg hTpos ω)]
  have hcs : (∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ * triKernel T ω) ^ 2 ≤
      ∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω := by
    let c₀ := ∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ * triKernel T ω
    have hsq_nn : 0 ≤ ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ - c₀) ^ 2 * triKernel T ω :=
      setIntegral_nonneg measurableSet_Icc fun ω _ => mul_nonneg (sq_nonneg _) (triKernel_nonneg hTpos ω)
    have hexp : ∀ ω, (‖g0Hat (ξ - ω)‖ - c₀) ^ 2 * triKernel T ω =
        ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω - (2 * c₀) * (‖g0Hat (ξ - ω)‖ * triKernel T ω) +
          c₀ ^ 2 * triKernel T ω := fun ω => by ring
    simp_rw [hexp] at hsq_nn
    have hi1 : IntegrableOn (fun ω => ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω) (Icc (-T) T) :=
      (by unfold g0Hat triKernel; fun_prop : Continuous _).integrableOn_Icc
    have hi2 : IntegrableOn (fun ω => ‖g0Hat (ξ - ω)‖ * triKernel T ω) (Icc (-T) T) :=
      (by unfold g0Hat triKernel; fun_prop : Continuous _).integrableOn_Icc
    have hi3 : IntegrableOn (fun ω => triKernel T ω) (Icc (-T) T) :=
      (by unfold triKernel; fun_prop : Continuous _).integrableOn_Icc
    have hsub : IntegrableOn (fun ω => ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω -
        (2 * c₀) * (‖g0Hat (ξ - ω)‖ * triKernel T ω)) (Icc (-T) T) := hi1.sub (hi2.const_mul _)
    rw [integral_add hsub (hi3.const_mul _),
      integral_sub hi1 (hi2.const_mul _), integral_const_mul, integral_const_mul,
      integral_triKernel hTpos] at hsq_nn
    nlinarith
  exact (sq_le_sq' (by linarith [norm_nonneg (∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ))]) h1).trans hcs

private lemma etaHat_inner_bound {T : ℝ} (hTpos : 0 < T) {ω : ℝ} (hω : ω ∈ Icc (-T) T) :
    Integrable (fun ξ : ℝ => (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω) ∧
      ∫ ξ : ℝ, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω ≤
        (fourierTestConstC0 * Real.exp (Real.pi * T)) * triKernel T ω := by
  have htri_nn : 0 ≤ triKernel T ω := triKernel_nonneg hTpos ω
  have hdom_ξ : Integrable (fun ξ : ℝ =>
      (Real.exp (Real.pi * T) * triKernel T ω) *
        ((2 * Real.pi) * Real.exp (1 / 4 - (ξ - ω) ^ 2) * Real.cosh (Real.pi * (ξ - ω)))) :=
    (integrable_gauss_cosh.comp_sub_right ω).const_mul _
  have hpt : ∀ ξ : ℝ, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω ≤
      (Real.exp (Real.pi * T) * triKernel T ω) *
        ((2 * Real.pi) * Real.exp (1 / 4 - (ξ - ω) ^ 2) * Real.cosh (Real.pi * (ξ - ω))) := fun ξ => by
    rw [norm_g0Hat_sq]
    have hcs := cosh_shift_le (ζ := ξ - ω) (ω := ω) (T := T) (abs_le.mpr hω)
    rw [sub_add_cancel] at hcs
    have h1 : (2 * Real.pi) * Real.exp (1 / 4 - (ξ - ω) ^ 2) * Real.cosh (Real.pi * ξ) * triKernel T ω ≤
        (2 * Real.pi) * Real.exp (1 / 4 - (ξ - ω) ^ 2) * (Real.exp (Real.pi * T) * Real.cosh (Real.pi * (ξ - ω))) *
          triKernel T ω := by gcongr
    linarith
  have hi : Integrable (fun ξ : ℝ => (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω) := by
    refine hdom_ξ.mono' (by unfold g0Hat triKernel; fun_prop : Measurable _).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le) htri_nn)]
    exact hpt ξ
  refine ⟨hi, ?_⟩
  calc ∫ ξ : ℝ, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω
      ≤ ∫ ξ : ℝ, (Real.exp (Real.pi * T) * triKernel T ω) *
          ((2 * Real.pi) * Real.exp (1 / 4 - (ξ - ω) ^ 2) * Real.cosh (Real.pi * (ξ - ω))) :=
        integral_mono hi hdom_ξ hpt
    _ = (fourierTestConstC0 * Real.exp (Real.pi * T)) * triKernel T ω := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun x : ℝ => (2 * Real.pi) * Real.exp (1 / 4 - x ^ 2) * Real.cosh (Real.pi * x)) ω]
        unfold fourierTestConstC0; ring

/-- The `cosh`-weighted test energy bound in Lemma 6:
`∫ ξ : ℝ, ‖etaHat T ξ‖ ^ 2 * Real.cosh (Real.pi * ξ) ≤ fourierTestConstC0 * Real.exp (Real.pi * T)`. -/
lemma etaHat_cosh_energy_le {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ξ : ℝ => ‖etaHat T ξ‖ ^ 2 * Real.cosh (Real.pi * ξ)) ∧
      ∫ ξ : ℝ, ‖etaHat T ξ‖ ^ 2 * Real.cosh (Real.pi * ξ) ≤
        fourierTestConstC0 * Real.exp (Real.pi * T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp only [etaHat, le_refl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    simp_rw [norm_g0Hat_sq]
    exact ⟨integrable_gauss_cosh, le_rfl⟩
  · have hnot : ¬ T ≤ 0 := not_le.mpr hTpos
    simp only [etaHat, hnot, ↓reduceIte]
    have hFub : Integrable (Function.uncurry fun (ξ : ℝ) (ω : ℝ) =>
        (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω)
        (volume.prod (volume.restrict (Icc (-T) T))) := by
      rw [integrable_prod_iff' (by unfold g0Hat triKernel; fun_prop : Measurable _).aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
        exact (etaHat_inner_bound hTpos hω).1
      · have hconst : IntegrableOn (fun _ : ℝ => fourierTestConstC0 * Real.exp (Real.pi * T) * (1 / T)) (Icc (-T) T) :=
          integrableOn_const (by simp [Real.volume_Icc])
        have hmeas_int : StronglyMeasurable (fun ω : ℝ =>
            ∫ ξ : ℝ, ‖(‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω‖) :=
          StronglyMeasurable.integral_prod_left
            ((by unfold g0Hat triKernel; fun_prop : Measurable _).stronglyMeasurable)
        refine hconst.mono' hmeas_int.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
        have htri_nn : 0 ≤ triKernel T ω := triKernel_nonneg hTpos ω
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hrew : ∀ ξ : ℝ, ‖(‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω‖ =
            (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω := fun ξ =>
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le) htri_nn)
        simp_rw [hrew]
        calc ∫ ξ : ℝ, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω
            ≤ (fourierTestConstC0 * Real.exp (Real.pi * T)) * triKernel T ω := (etaHat_inner_bound hTpos hω).2
          _ ≤ (fourierTestConstC0 * Real.exp (Real.pi * T)) * (1 / T) := by
              gcongr; exact mul_nonneg fourierTestConstC0_pos.le (Real.exp_nonneg _); exact triKernel_le_inv hTpos ω
    have hmaj_int : Integrable (fun ξ : ℝ =>
        ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω) :=
      hFub.integral_prod_left
    have hmeas_lhs : Measurable (fun ξ : ℝ =>
        ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 * Real.cosh (Real.pi * ξ)) := by
      have h1 : StronglyMeasurable (fun ξ : ℝ => ∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)) :=
        StronglyMeasurable.integral_prod_right
          ((by unfold g0Hat triKernel; fun_prop : Measurable _).stronglyMeasurable)
      exact (h1.measurable.norm.pow_const 2).mul (by fun_prop)
    have hpt_le : ∀ ξ : ℝ,
        ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 * Real.cosh (Real.pi * ξ) ≤
          ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω := fun ξ => by
      calc ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 * Real.cosh (Real.pi * ξ)
          ≤ (∫ ω in Icc (-T) T, ‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω) * Real.cosh (Real.pi * ξ) :=
            mul_le_mul_of_nonneg_right (etaHat_jensen hTpos ξ) (Real.cosh_pos _).le
        _ = ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ ^ 2 * triKernel T ω) * Real.cosh (Real.pi * ξ) :=
            (integral_mul_const _ _).symm
        _ = ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω :=
            setIntegral_congr_fun measurableSet_Icc fun ω _ => by ring
    have hint_lhs : Integrable (fun ξ : ℝ =>
        ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 * Real.cosh (Real.pi * ξ)) := by
      refine hmaj_int.mono' hmeas_lhs.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_le ξ
    refine ⟨hint_lhs, ?_⟩
    calc ∫ ξ : ℝ, ‖∫ ω in Icc (-T) T, g0Hat (ξ - ω) * (triKernel T ω : ℂ)‖ ^ 2 * Real.cosh (Real.pi * ξ)
        ≤ ∫ ξ : ℝ, ∫ ω in Icc (-T) T, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω :=
          integral_mono hint_lhs hmaj_int hpt_le
      _ = ∫ ω in Icc (-T) T, ∫ ξ : ℝ, (‖g0Hat (ξ - ω)‖ ^ 2 * Real.cosh (Real.pi * ξ)) * triKernel T ω :=
          integral_integral_swap hFub
      _ ≤ ∫ ω in Icc (-T) T, (fourierTestConstC0 * Real.exp (Real.pi * T)) * triKernel T ω :=
          setIntegral_mono_on hFub.integral_prod_right
            ((continuous_triKernel T).integrableOn_Icc.const_mul _)
            measurableSet_Icc fun ω hω => (etaHat_inner_bound hTpos hω).2
      _ = fourierTestConstC0 * Real.exp (Real.pi * T) := by
          rw [integral_const_mul, integral_triKernel hTpos, mul_one]

/-! ### Lemma 6 for the Actual Optimal Law -/

private lemma integrable_etaHat {T : ℝ} (hT : 0 ≤ T) : Integrable (etaHat T) := by
  have hη_int := (etaHat_cosh_energy_le hT).1
  refine (hη_int.add (integrable_inv_cosh Real.pi_pos)).mono'
    (measurable_etaHat T).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hc_pos : 0 < Real.cosh (Real.pi * ξ) := Real.cosh_pos _
  have hsq := sq_nonneg (‖etaHat T ξ‖ * Real.sqrt (Real.cosh (Real.pi * ξ)) - (Real.sqrt (Real.cosh (Real.pi * ξ)))⁻¹)
  have h1' : (‖etaHat T ξ‖ * Real.sqrt (Real.cosh (Real.pi * ξ)) - (Real.sqrt (Real.cosh (Real.pi * ξ)))⁻¹) ^ 2 =
      ‖etaHat T ξ‖ ^ 2 * Real.cosh (Real.pi * ξ) - 2 * ‖etaHat T ξ‖ + (Real.cosh (Real.pi * ξ))⁻¹ := by
    have hs := Real.sq_sqrt hc_pos.le
    have hne : Real.sqrt (Real.cosh (Real.pi * ξ)) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    field_simp [hne]; rw [hs]; ring
  dsimp only [Pi.add_apply]
  linarith [hsq, h1', norm_nonneg (etaHat T ξ)]

private lemma mellin_nu_hat {lam : ℝ} (hlam0 : 0 < lam) (ξ : ℝ) :
    ∫ x in Iic (Real.log (1 / lam)), ((Real.exp (x / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * x) =
      ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) := by
  let U := Real.log (1 / lam)
  rw [integral_Iic_eq_integral_Iio]
  have himg : (fun x : ℝ => Real.exp (-x)) '' Iio U = Ioi lam := by
    ext r; simp only [Set.mem_image, mem_Iio, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : Real.exp (-U) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp (-U) = lam := by dsimp [U]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hlam0]
      linarith
    · intro hr
      refine ⟨-Real.log r, ?_, by rw [neg_neg, Real.exp_log (lt_trans hlam0 hr)]⟩
      dsimp [U]; rw [one_div, Real.log_inv]; exact neg_lt_neg (Real.log_lt_log hlam0 hr)
  have hinj : Set.InjOn (fun x : ℝ => Real.exp (-x)) (Iio U) := fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  have hderiv : ∀ x ∈ Iio U, HasDerivWithinAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) (Iio U) x := fun x _ => by
    simpa using ((hasDerivAt_id x).neg.exp).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Iio fun x _ => ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (-x)).ne'),
    ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

set_option maxHeartbeats 400000 in
private lemma mellin_fourier_pair {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam u T : ℝ} (hc0 : 0 < c) (hlam0 : 0 < lam) (hT : 0 ≤ T) :
    ((∑ i, μ.p i * phiT T (-Real.log (μ.r i) - u) -
        c * ∫ x in Iic (Real.log (1 / lam)), phiT T (x - u) : ℝ) : ℂ) =
      ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) * starRingEnd ℂ (mHat μ c lam ξ) := by
  let U := Real.log (1 / lam)
  have hη_L1 : Integrable (etaHat T) := integrable_etaHat hT
  have hphi_rep : ∀ x : ℝ, ((phiT T (x - u) : ℝ) : ℂ) =
      ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) * (((Real.exp (x / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * x)) := fun x => by
    have h1 := integral_cexp_etaHat hT (x - u)
    have hscale : ((Real.exp ((x - u) / 2) : ℝ) : ℂ) * ((Real.exp (-(x - u) / 2) * phiT T (x - u) : ℝ) : ℂ) =
        ((phiT T (x - u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add]
      have : (x - u) / 2 + -(x - u) / 2 = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [← hscale, ← h1]
    have he1 : ((Real.exp ((x - u) / 2) : ℝ) : ℂ) = ((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp (x / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hrew : ((Real.exp ((x - u) / 2) : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ξ : ℝ, Complex.exp (I * ξ * ((x - u : ℝ) : ℂ)) * etaHat T ξ) =
        ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (((Real.exp (x / 2) : ℝ) : ℂ) * ∫ ξ : ℝ, Complex.exp (I * ξ * ((x - u : ℝ) : ℂ)) * etaHat T ξ) := by
      rw [he1]; ring
    rw [hrew, ← integral_const_mul]
    refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have he2 : Complex.exp (I * ξ * ((x - u : ℝ) : ℂ)) = Complex.exp (-I * ξ * u) * Complex.exp (I * ξ * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he2]; ring
  have hFub_nu : Integrable (Function.uncurry fun (x : ℝ) (ξ : ℝ) =>
      etaHat T ξ * Complex.exp (-I * ξ * u) * (((Real.exp (x / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * x)))
      ((volume.restrict (Iic U)).prod volume) := by
    have hx_int : IntegrableOn (fun x : ℝ => Real.exp (x / 2)) (Iic U) := by
      have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y)) (Ioi (-U)) :=
        integrableOn_exp_mul_Ioi (by norm_num) (-U)
      have h3 : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (-x))) (Iio U) := by
        simpa [Set.neg_Ioi, neg_neg] using h2.comp_neg
      have h4 : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (-x))) (Iic U) :=
        h3.congr_set_ae Iio_ae_eq_Iic.symm
      exact h4.congr_fun (fun x _ => by dsimp only; congr 1; ring) measurableSet_Iic
    have hmeas_Fub : Measurable (Function.uncurry fun (x : ℝ) (ξ : ℝ) =>
        etaHat T ξ * Complex.exp (-I * ξ * u) * (((Real.exp (x / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * x))) :=
      (((measurable_etaHat T).comp measurable_snd).mul
        (by fun_prop : Measurable (fun p : ℝ × ℝ => Complex.exp (-I * p.2 * u)))).mul
        (by fun_prop : Measurable (fun p : ℝ × ℝ => ((Real.exp (p.1 / 2) : ℝ) : ℂ) * Complex.exp (I * p.2 * p.1)))
    refine (hx_int.mul_prod hη_L1.norm).mono' hmeas_Fub.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hr1 : (-I * (p.2 : ℂ) * (u : ℂ)).re = 0 := by simp
    have hr2 : (I * (p.2 : ℂ) * (p.1 : ℂ)).re = 0 := by simp
    rw [hr1, hr2, Real.exp_zero, mul_one, mul_one, mul_comm]
  have hnu_eq : ((∫ x in Iic U, phiT T (x - u) : ℝ) : ℂ) =
      ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) * ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) := by
    have hlift : ((∫ x in Iic U, phiT T (x - u) : ℝ) : ℂ) =
        ∫ x in Iic U, ((phiT T (x - u) : ℝ) : ℂ) := integral_ofReal.symm
    rw [hlift]
    simp_rw [hphi_rep]
    rw [integral_const_mul, integral_integral_swap hFub_nu]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [integral_const_mul, mellin_nu_hat hlam0 ξ]
  have hmu_eq : ((∑ i, μ.p i * phiT T (-Real.log (μ.r i) - u) : ℝ) : ℂ) =
      ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
          ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hphi_rep]
    have hpull_c : ∑ x : Fin m, (μ.p x : ℂ) * (((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
            (((Real.exp (-Real.log (μ.r x) / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * ((-Real.log (μ.r x) : ℝ) : ℂ)))) =
        ((Real.exp (-u / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∑ x : Fin m, (μ.p x : ℂ) * ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
            (((Real.exp (-Real.log (μ.r x) / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * ((-Real.log (μ.r x) : ℝ) : ℂ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull_c]
    have hterm_int : ∀ i : Fin m, Integrable (fun ξ : ℝ =>
        etaHat T ξ * Complex.exp (-I * ξ * u) *
          ((μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ))) := fun i => by
      refine (hη_L1.norm.const_mul (μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ)))).mono'
        ((((measurable_etaHat T).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      have hre : (-(1 / 2 : ℂ) - I * ξ).re = -(1 / 2 : ℝ) := by simp
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (μ.hp_pos i).le, Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i), hre]
      have hr1 : (-I * (ξ : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hr1, Real.exp_zero, mul_one, mul_comm]
    have hsum_in : ∀ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
          ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) =
        ∑ i : Fin m, etaHat T ξ * Complex.exp (-I * ξ * u) *
          ((μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) := fun ξ => Finset.mul_sum _ _ _
    simp_rw [hsum_in]
    rw [integral_finset_sum_c _ fun i _ => hterm_int i]
    refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hr_pow : ((Real.exp (-Real.log (μ.r i) / 2) : ℝ) : ℂ) * Complex.exp (I * ξ * ((-Real.log (μ.r i) : ℝ) : ℂ)) =
        (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (μ.hr_pos i).ne'),
        ← Complex.ofReal_log (μ.hr_pos i).le, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only
    rw [← hr_pow]; ring
  have hconj_m : ∀ ξ : ℝ, starRingEnd ℂ (mHat μ c lam ξ) =
      (∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) -
        (c : ℂ) * ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) := fun ξ => by
    unfold mHat
    rw [map_sub, map_sum, map_mul, Complex.conj_ofReal, ← integral_conj]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      refine congrArg ((μ.p i : ℂ) * ·) ?_
      have h := (Complex.cpow_conj (μ.r i : ℂ) (-(1 / 2 : ℂ) + I * ξ)
        (by rw [Complex.arg_ofReal_of_nonneg (μ.hr_pos i).le]; exact Real.pi_pos.ne)).symm
      simpa [Complex.conj_ofReal, map_ofNat, sub_eq_add_neg] using h
    · refine congrArg ((c : ℂ) * ·) ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have h := (Complex.cpow_conj (r : ℂ) (-(3 / 2 : ℂ) + I * ξ)
        (by rw [Complex.arg_ofReal_of_nonneg (lt_trans hlam0 hr).le]; exact Real.pi_pos.ne)).symm
      simpa [Complex.conj_ofReal, map_ofNat, sub_eq_add_neg] using h
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hmu_eq, hnu_eq]
  have hsub_int : (∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
          ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) -
        (c : ℂ) * (∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) *
          ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) =
      ∫ ξ : ℝ, etaHat T ξ * Complex.exp (-I * ξ * u) * starRingEnd ℂ (mHat μ c lam ξ) := by
    have hi_mu : Integrable (fun ξ : ℝ => etaHat T ξ * Complex.exp (-I * ξ * u) *
        ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) := by
      let M_A := ∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ))
      refine (hη_L1.norm.const_mul M_A).mono'
        ((((measurable_etaHat T).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hr1 : (-I * (ξ : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hr1, Real.exp_zero, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.hp_pos i).le,
        Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i)]; simp
    have hi_nu : Integrable (fun ξ : ℝ => (c : ℂ) * (etaHat T ξ * Complex.exp (-I * ξ * u) *
        ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ))) := by
      have hmeas_B : Measurable (fun ξ : ℝ => ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) :=
        (StronglyMeasurable.integral_prod_right
          ((by fun_prop : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * p.1))).stronglyMeasurable)).measurable
      refine (hη_L1.norm.const_mul (c * (2 * lam ^ (-(1 / 2 : ℝ))))).mono'
        ((measurable_const.mul (((measurable_etaHat T).mul (by fun_prop)).mul hmeas_B)).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, Complex.norm_exp]
      have hr1 : (-I * (ξ : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hr1, Real.exp_zero, mul_one]
      have hB : ‖∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)‖ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by
        have hre : (-(3 / 2 : ℂ) - I * ξ).re = -(3 / 2 : ℝ) := by simp
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hlam0 hr), hre],
          integral_rpow_neg_three_halves hlam0]
      calc c * (‖etaHat T ξ‖ * ‖∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)‖)
          ≤ c * (‖etaHat T ξ‖ * (2 * lam ^ (-(1 / 2 : ℝ)))) := by gcongr
        _ = c * (2 * lam ^ (-(1 / 2 : ℝ))) * ‖etaHat T ξ‖ := by ring
    rw [← integral_const_mul, ← integral_sub hi_mu hi_nu]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hconj_m ξ]; ring
  rw [← hsub_int]; ring

/-- **Lemma 6 (Actual Optimal Law — Localized Fourier Test Bound):**
For every `P > 0` with `λ = C'(P) ≤ 1`, `c = (optScaleM opt P)⁻¹`, `U = log(1 / λ)`,
and all `u : ℝ`, `T ≥ 0`:
`|∑ i, p_i φ_T(-log r_i - u) - c ∫_{-∞}^U φ_T(x - u) dx| ≤ C₂ √c exp((π T - u) / 2)`. -/
theorem localized_fourier_test_bound_actual (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlam1 : deriv rayleighCapacity P ≤ 1) (u : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let μ := (opt.law P hP).toFiniteRateInput
    let lam := deriv rayleighCapacity P
    let c := (optScaleM opt P)⁻¹
    let U := Real.log (1 / lam)
    |∑ i, μ.p i * phiT T (-Real.log (μ.r i) - u) - c * ∫ x in Iic U, phiT T (x - u)| ≤
      fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * T - u) / 2) := by
  intro μ lam c U
  have : NeZero (opt.card P) := ⟨by have := optimal_card_ge_two opt hP; omega⟩
  have hlam0 : 0 < lam := deriv_rayleighCapacity_pos opt hP
  have hc0 : 0 < c := inv_pos.mpr (Real.exp_pos _)
  obtain ⟨hm_int, hm_energy⟩ := mellin_plancherel_energy_bound_actual opt hP hlam1
  obtain ⟨hη_int, hη_energy⟩ := etaHat_cosh_energy_le hT
  have hpair := mellin_fourier_pair μ (u := u) hc0 hlam0 hT
  have hnorm_le : |∑ i, μ.p i * phiT T (-Real.log (μ.r i) - u) - c * ∫ x in Iic U, phiT T (x - u)| ≤
      Real.exp (-u / 2) * (1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖etaHat T ξ‖ * ‖mHat μ c lam ξ‖ := by
    have h1 := congrArg norm hpair
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h1
    rw [h1, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_exp, RCLike.norm_conj]
    have hr1 : (-I * (ξ : ℂ) * (u : ℂ)).re = 0 := by simp
    rw [hr1, Real.exp_zero, mul_one]
  refine hnorm_le.trans (localized_fourier_test_bound hc0.le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ?_ (measurable_etaHat T).norm.aestronglyMeasurable hm_int hη_int hm_energy hη_energy)
  unfold mHat
  have hmeas_B : Measurable (fun ξ : ℝ => ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)) :=
    (StronglyMeasurable.integral_prod_right
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-(3 / 2 : ℂ) + I * p.1))).stronglyMeasurable)).measurable
  exact (((by fun_prop : Measurable _).sub (measurable_const.mul hmeas_B)).norm).aestronglyMeasurable

/-! ### Theorem 6 for the Actual Optimal Law and Cardinality -/

/-- Number of support points of `opt.law P hP` whose log-amplitude `-log r_i` lies in `(α L, β L)`. -/
noncomputable def optLogSupportCount (opt : CitedOptimalLaw) (α β L P : ℝ) : ℕ :=
  if h : 0 < P then
    (Finset.univ.filter fun i : Fin (opt.card P) =>
      α * L < -Real.log ((opt.law P h).r i) ∧ -Real.log ((opt.law P h).r i) < β * L).card
  else 0

private lemma gaussian_moment_le {x a b : ℝ} (hx : 0 < x) :
    ∫ u in Icc a b, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) ≤ x + 1 := by
  have hint_all : Integrable (fun u : ℝ => (x + |u - x|) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2))) := by
    have h1 : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have h2 : Integrable (fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := by
      have hpos : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) * v) (Ioi (0 : ℝ)) := by
        have hdom : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 4 : ℝ) * v ^ 2)) (Ioi (0 : ℝ)) :=
          (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
        refine (hdom.const_mul 4).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv' : 0 < v := hv
        rw [Real.norm_of_nonneg (by positivity)]
        have h1' : v ≤ 4 * Real.exp ((1 / 4 : ℝ) * v ^ 2) := by
          have := Real.add_one_le_exp ((1 / 4 : ℝ) * v ^ 2); nlinarith [sq_nonneg (v - 2)]
        calc Real.exp (-(1 / 2 : ℝ) * v ^ 2) * v
            ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) * (4 * Real.exp ((1 / 4 : ℝ) * v ^ 2)) :=
              mul_le_mul_of_nonneg_left h1' (Real.exp_nonneg _)
          _ = 4 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hneg : IntegrableOn (fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) (Iio (0 : ℝ)) := by
        have h1' : IntegrableOn (fun v : ℝ => |-v| * Real.exp (-(1 / 2 : ℝ) * (-v) ^ 2)) (Ioi (0 : ℝ)) :=
          hpos.congr_fun (fun v hv => by rw [abs_neg, abs_of_pos hv, neg_sq, mul_comm]) measurableSet_Ioi
        simpa [Set.neg_Ioi] using h1'.comp_neg
      rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hneg, (hpos.congr_fun (fun v hv => by rw [abs_of_pos hv, mul_comm]) measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm⟩
    have htot := ((h1.const_mul x).add h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact (htot.comp_sub_right x).congr (Eventually.of_forall fun u => by
      dsimp only [Pi.add_apply]
      have : -(x - u) ^ 2 / 2 = -(1 / 2 : ℝ) * (u - x) ^ 2 := by ring
      rw [this]; ring)
  have hle1 : ∫ u in Icc a b, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) ≤
      ∫ u in Icc a b, (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) := by
    refine setIntegral_mono_on (by fun_prop : Continuous _).integrableOn_Icc hint_all.integrableOn
      measurableSet_Icc fun u _ => mul_le_mul_of_nonneg_right (by linarith [le_abs_self (u - x)]) (by positivity)
  have hle2 : ∫ u in Icc a b, (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) ≤
      ∫ u : ℝ, (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) :=
    setIntegral_le_integral hint_all (Eventually.of_forall fun u =>
      mul_nonneg (by linarith [abs_nonneg (u - x)]) (by positivity))
  have heval : ∫ u : ℝ, (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2)) ≤
      x + 1 := by
    have hrew : (fun u : ℝ => (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - u) ^ 2 / 2))) =
        fun u => (x + |u - x|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (u - x) ^ 2)) := by
      ext u; congr 3; ring
    rw [hrew, integral_sub_right_eq_self (μ := volume) (fun v : ℝ => (x + |v|) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2))) x]
    have h1 : Integrable (fun v : ℝ => x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2))) :=
      ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _).const_mul _
    have h2_int : Integrable (fun v : ℝ => |v| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2))) := by
      have h1' := hint_all.comp_add_right x
      have hsub := h1'.sub h1
      exact hsub.congr (Eventually.of_forall fun v => by
        dsimp only [Pi.sub_apply]
        have : -(x - (v + x)) ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 := by ring
        rw [add_sub_cancel_right, this]; ring)
    have hsplit_v : (fun v : ℝ => (x + |v|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2))) =
        fun v => x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) +
          |v| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := by ext v; ring
    rw [hsplit_v, integral_add h1 h2_int]
    have hv1 : ∫ v : ℝ, x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) = x := by
      rw [integral_const_mul, integral_const_mul, integral_gaussian (1 / 2 : ℝ),
        show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
    have hv2 : ∫ v : ℝ, |v| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) ≤ 1 := by
      have hpos_v : ∫ v in Ioi (0 : ℝ), v * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 1 := by
        have hF : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -Real.exp (-(1 / 2 : ℝ) * t ^ 2))
            (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) v := fun v _ => by
          have h := ((hasDerivAt_pow 2 v).const_mul (-(1 / 2 : ℝ))).exp.neg
          convert h using 1; ring
        have hlimInf : Tendsto (fun t : ℝ => -Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
          have h : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) atTop atBot :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
          simpa using (Real.tendsto_exp_atBot.comp h).neg
        have hint_p : IntegrableOn (fun v : ℝ => v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) (Ioi (0 : ℝ)) :=
          (h2_int.const_mul (Real.sqrt (2 * Real.pi))).integrableOn.congr_fun (fun v hv => by
            dsimp only; rw [abs_of_pos hv]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']) measurableSet_Ioi
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF hint_p hlimInf
        have h0 : (-Real.exp (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2)) = -1 := by norm_num
        linarith
      have heval_abs : ∫ v : ℝ, |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 2 := by
        have hi_abs : Integrable (fun v : ℝ => |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
          (h2_int.const_mul (Real.sqrt (2 * Real.pi))).congr (Eventually.of_forall fun v => by
            dsimp only; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne'])
        have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) :=
          Set.disjoint_left.mpr fun t h1 h2 => not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
        rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
          setIntegral_union hdisj measurableSet_Ici hi_abs.integrableOn hi_abs.integrableOn,
          integral_Ici_eq_integral_Ioi]
        have h1' : ∫ v in Ioi (0 : ℝ), |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 1 := by
          rw [setIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [abs_of_pos hv]]; exact hpos_v
        have h2' : ∫ v in Iio (0 : ℝ), |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 1 := by
          rw [← integral_Iic_eq_integral_Iio, show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
          rw [setIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [abs_neg, abs_of_pos hv, neg_sq]]
          exact hpos_v
        rw [h1', h2']; norm_num
      have hpull : ∫ v : ℝ, |v| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * ∫ v : ℝ, |v| * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [hpull, heval_abs, inv_mul_eq_div, div_le_one (Real.sqrt_pos.mpr (by positivity))]
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    linarith
  exact (hle1.trans hle2).trans heval

set_option maxHeartbeats 600000 in
private lemma theorem_6_inner_interval (opt : CitedOptimalLaw)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop,
      (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ ≤
        (optLogSupportCount opt α β L (Real.exp L - 1) : ℝ) / L ^ 2 := by
  let K_loc : ℝ → ℝ → ℝ → ℕ := fun α β L => optLogSupportCount opt α β L (Real.exp L - 1)
  show ∀ᶠ L in atTop, (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ ≤ (K_loc α β L : ℝ) / L ^ 2
  -- Choose η > 0 small enough that ((1 - η)(β² - α²)/2 - η) / (2 π² + η) ≥ (β² - α²)/(4 π²) - δ
  have hlim_η : Tendsto (fun η : ℝ => ((1 - η) * (β ^ 2 - α ^ 2) / 2 - η) / (2 * Real.pi ^ 2 + η))
      (𝓝 0) (𝓝 ((β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2))) := by
    have hnum : Tendsto (fun η : ℝ => (1 - η) * (β ^ 2 - α ^ 2) / 2 - η) (𝓝 0) (𝓝 ((β ^ 2 - α ^ 2) / 2)) := by
      have h0 : (1 - (0 : ℝ)) * (β ^ 2 - α ^ 2) / 2 - 0 = (β ^ 2 - α ^ 2) / 2 := by ring
      rw [← h0]
      exact (((tendsto_const_nhds.sub tendsto_id).mul_const _).div_const 2).sub tendsto_id
    have hden : Tendsto (fun η : ℝ => 2 * Real.pi ^ 2 + η) (𝓝 0) (𝓝 (2 * Real.pi ^ 2)) := by
      have h := (tendsto_const_nhds (x := 2 * Real.pi ^ 2)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      rwa [add_zero] at h
    have hq := hnum.div hden (by positivity)
    have hval : (β ^ 2 - α ^ 2) / 2 / (2 * Real.pi ^ 2) = (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) := by ring
    rwa [hval] at hq
  obtain ⟨η, hη_pos, hη_lt1, hη_good⟩ : ∃ η > 0, η < 1 ∧
      (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ ≤ ((1 - η) * (β ^ 2 - α ^ 2) / 2 - η) / (2 * Real.pi ^ 2 + η) := by
    have hev := (hlim_η.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (lt_mem_nhds (sub_lt_self _ hδ))
    have hioo : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨η, ⟨hη_gt, hη_lt1⟩, hη_lt⟩ := (hioo.and hev).exists
    exact ⟨η, hη_gt, hη_lt1, hη_lt.le⟩
  have hinner_body : ∀ᶠ L in atTop,
      (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ ≤ (K_loc α β L : ℝ) / L ^ 2 := by
    -- Asymptotic bounds as L → ∞ (P = exp L - 1 → ∞):
    -- 1. lam(P) ≤ 1 eventually
    have hP_top : Tendsto (fun L : ℝ => Real.exp L - 1) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds
    have hlam_le1 : ∀ᶠ L in atTop, deriv rayleighCapacity (Real.exp L - 1) ≤ 1 :=
      (hP_top.eventually ((deriv_rayleighCapacity_tendsto_zero opt).eventually (gt_mem_nhds one_pos))).mono
        fun _ h => h.le
    -- 2. c⁻¹ = optScaleM opt P ≤ exp(h + κ₀) * (1 + L) =: M_const * (1 + L)
    let M_const := Real.exp (rayleighH + rayleighKappa0)
    have hM_const_pos : 0 < M_const := Real.exp_pos _
    have hinv_c_le : ∀ᶠ L in atTop, ∀ hP : 0 < Real.exp L - 1,
        (optScaleM opt (Real.exp L - 1)) ≤ M_const * (1 + L) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL hP
      have hC_le := rayleighCapacity_le_log_one_add_L hP.le
      have hlog : Real.log (1 + (Real.exp L - 1)) = L := by rw [add_sub_cancel, Real.log_exp]
      rw [hlog] at hC_le
      have hJ_le : optDualJ opt (Real.exp L - 1) ≤ Real.log (1 + L) + rayleighKappa0 := by
        unfold optDualJ
        have hlam_p := deriv_rayleighCapacity_pos opt hP
        nlinarith
      unfold optScaleM
      calc Real.exp (rayleighH + optDualJ opt (Real.exp L - 1))
          ≤ Real.exp (rayleighH + (Real.log (1 + L) + rayleighKappa0)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (rayleighH + rayleighKappa0) * Real.exp (Real.log (1 + L)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = M_const * (1 + L) := by rw [Real.exp_log (by linarith)]
    -- 3. U = log(1/lam) ≥ ((1 + β) / 2) * L eventually (from concavity C'(P) ≤ C(P) / P)
    have hU_ge : ∀ᶠ L in atTop, (1 + β) / 2 * L ≤ Real.log (1 / deriv rayleighCapacity (Real.exp L - 1)) := by
      have hgap_pos : 0 < (1 - β) / 2 := half_pos (sub_pos.mpr hβ)
      have hκ_nn : 0 ≤ rayleighKappa0 := by
        have h0 := rayleighCapacity_le_log_one_add_L le_rfl
        rw [rayleighCapacity_zero, add_zero, Real.log_one, add_zero, Real.log_one, zero_add] at h0
        exact h0
      -- 2 * (L + κ₀) * exp(-L) ≤ exp(-((1 + β) / 2) * L) eventually, since (L + κ₀) * exp(-((1 - β)/2) * L) → 0!
      have hdecay : Tendsto (fun L : ℝ => 2 * (L + rayleighKappa0) * Real.exp (-((1 - β) / 2) * L)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℝ => L * Real.exp (-((1 - β) / 2) * L)) atTop (𝓝 0) := by
          have hb := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hs : Tendsto (fun L : ℝ => ((1 - β) / 2) * L) atTop atTop := tendsto_id.const_mul_atTop hgap_pos
          have hq := (hb.comp hs).div_const ((1 - β) / 2)
          rw [zero_div] at hq
          refine hq.congr fun L => by dsimp; rw [pow_one]; field_simp [hgap_pos.ne']
        have h2 : Tendsto (fun L : ℝ => Real.exp (-((1 - β) / 2) * L)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap_pos))
        have h3 := (h1.add (h2.const_mul rayleighKappa0)).const_mul 2
        simp only [mul_zero, add_zero] at h3
        exact h3.congr fun L => by ring
      filter_upwards [eventually_gt_atTop (2 : ℝ), hdecay.eventually (gt_mem_nhds one_pos)] with L hL hdec
      have hP : 0 < Real.exp L - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hP_ge : Real.exp L / 2 ≤ Real.exp L - 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp L := by
          have := Real.add_one_le_exp L; linarith
        linarith
      -- Concavity of C gives C'(P) ≤ C(P) / P
      have hC'_le : deriv rayleighCapacity (Real.exp L - 1) ≤ rayleighCapacity (Real.exp L - 1) / (Real.exp L - 1) := by
        have hconc : rayleighCapacity 0 ≤ rayleighCapacity (Real.exp L - 1) +
            deriv rayleighCapacity (Real.exp L - 1) * (0 - (Real.exp L - 1)) := by
          have hsec : ∀ Q ∈ Ioo (0 : ℝ) (Real.exp L - 1),
              (rayleighCapacity (Real.exp L - 1) - rayleighCapacity Q) / ((Real.exp L - 1) - Q) ≤
                (rayleighCapacity (Real.exp L - 1) - rayleighCapacity 0) / ((Real.exp L - 1) - 0) := by
            intro Q hQ
            have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x => -rayleighCapacity x) :=
              rayleighCapacity_concaveOn.neg
            have h1 := hconv.secant_mono (Set.mem_Ici.mpr hP.le) (Set.mem_Ici.mpr le_rfl)
              (Set.mem_Ici.mpr hQ.1.le) (ne_of_lt hP) (ne_of_lt hQ.2) hQ.1.le
            have hrew1 : (-rayleighCapacity 0 - -rayleighCapacity (Real.exp L - 1)) / (0 - (Real.exp L - 1)) =
                -((rayleighCapacity (Real.exp L - 1) - rayleighCapacity 0) / ((Real.exp L - 1) - 0)) := by
              rw [show (0 : ℝ) - (Real.exp L - 1) = -((Real.exp L - 1) - 0) by ring, div_neg]; ring
            have hrew2 : (-rayleighCapacity Q - -rayleighCapacity (Real.exp L - 1)) / (Q - (Real.exp L - 1)) =
                -((rayleighCapacity (Real.exp L - 1) - rayleighCapacity Q) / ((Real.exp L - 1) - Q)) := by
              rw [show Q - (Real.exp L - 1) = -((Real.exp L - 1) - Q) by ring, div_neg]; ring
            rw [hrew1, hrew2] at h1; linarith
          have hlim : Tendsto (fun Q => (rayleighCapacity (Real.exp L - 1) - rayleighCapacity Q) / ((Real.exp L - 1) - Q))
              (𝓝[<] (Real.exp L - 1)) (𝓝 (deriv rayleighCapacity (Real.exp L - 1))) := by
            have hd := hasDerivAt_rayleighCapacity opt hP
            rw [hd.deriv]
            have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
              (nhdsWithin_mono _ (show Iio (Real.exp L - 1) ⊆ {Real.exp L - 1}ᶜ from fun x hx => ne_of_lt hx))
            refine h.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with Q hQ
            rw [slope_def_field, show Q - (Real.exp L - 1) = -((Real.exp L - 1) - Q) by ring, div_neg]; ring
          have hle := le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hP] with Q hQ; exact hsec Q hQ)
          rw [sub_zero, le_div_iff₀ hP] at hle; linarith
        rw [rayleighCapacity_zero] at hconc
        rw [le_div_iff₀ hP]; linarith
      have hC_le := rayleighCapacity_le_log_one_add_L hP.le
      have hlog : Real.log (1 + (Real.exp L - 1)) = L := by rw [add_sub_cancel, Real.log_exp]
      rw [hlog] at hC_le
      have hlogL : Real.log (1 + L) ≤ L := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + L)]
      have hlam_pos := deriv_rayleighCapacity_pos opt hP
      have hlam_le : deriv rayleighCapacity (Real.exp L - 1) ≤ Real.exp (-((1 + β) / 2) * L) := by
        calc deriv rayleighCapacity (Real.exp L - 1)
            ≤ (L + rayleighKappa0) / (Real.exp L / 2) :=
              hC'_le.trans (div_le_div₀ (by linarith) (by linarith) (by positivity) hP_ge)
          _ = (2 * (L + rayleighKappa0) * Real.exp (-((1 - β) / 2) * L)) * Real.exp (-((1 + β) / 2) * L) := by
              rw [mul_assoc, ← Real.exp_add, show -((1 - β) / 2) * L + -((1 + β) / 2) * L = -L by ring, Real.exp_neg]
              field_simp [(Real.exp_pos L).ne']
          _ ≤ 1 * Real.exp (-((1 + β) / 2) * L) := mul_le_mul_of_nonneg_right hdec.le (Real.exp_nonneg _)
          _ = Real.exp (-((1 + β) / 2) * L) := one_mul _
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hlam_pos hlam_le
      rw [Real.log_exp] at this; linarith
    -- 4. Combine atom bound (38) and Gaussian smoothing to invoke atom_counting_density_step!
    -- Elementary asymptotic conditions on L:
    have hlog_div : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1_ev : ∀ᶠ L in atTop, 10 * Real.log L / (α * L) ≤ min (1 / 2) (η / (16 * Real.pi ^ 2)) := by
      have hlim : Tendsto (fun L : ℝ => 10 * Real.log L / (α * L)) atTop (𝓝 0) := by
        have h := hlog_div.const_mul (10 / α)
        rw [mul_zero] at h
        exact h.congr fun L => by ring
      exact (hlim.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))).mono fun _ h => h.le
    have h2_ev : ∀ᶠ L in atTop,
        (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)) * (β * L + 1)) ≤ η / 4 := by
      have hlim : Tendsto (fun L : ℝ => fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)) * (β * L + 1))
          atTop (𝓝 0) := by
        -- Bound by C * L^(-3) → 0
        have hinv : Tendsto (fun L : ℝ => (fourierTestConstC2 * Real.sqrt (2 * M_const) * (β + 1)) * L⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul (fourierTestConstC2 * Real.sqrt (2 * M_const) * (β + 1))
        refine squeeze_zero' ?_ ?_ hinv
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
          exact mul_nonneg (mul_nonneg (mul_nonneg fourierTestConstC2_pos.le (Real.sqrt_nonneg _))
            (Real.rpow_nonneg (by linarith) _)) (by nlinarith)
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
          have hL0 : 0 < L := by linarith
          have hsq : Real.sqrt (M_const * (1 + L)) ≤ Real.sqrt (2 * M_const) * L := by
            have h1 : Real.sqrt (2 * M_const) * L = Real.sqrt (2 * M_const * L ^ 2) := by
              rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * M_const) (L ^ 2), Real.sqrt_sq hL0.le]
            rw [h1]
            exact Real.sqrt_le_sqrt (by
              calc M_const * (1 + L) ≤ M_const * (2 * L ^ 2) :=
                    mul_le_mul_of_nonneg_left (by nlinarith) hM_const_pos.le
                _ = 2 * M_const * L ^ 2 := by ring)
          have hpow : L ^ (-(5 : ℝ)) * L * (β * L + 1) ≤ (β + 1) * L⁻¹ := by
            have h1 : L ^ (-(5 : ℝ)) = (L ^ 5)⁻¹ := by
              rw [Real.rpow_neg hL0.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
            rw [h1, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL0 5)]
            have hL2 : L ^ 2 ≤ L ^ 4 := by nlinarith [sq_nonneg (L - 1)]
            have hL1 : L ≤ L ^ 4 := by nlinarith [sq_nonneg (L - 1)]
            have : (β + 1) * L⁻¹ * L ^ 5 = (β + 1) * L ^ 4 := by field_simp [hL0.ne']
            rw [this]; nlinarith
          have hC2_nn : 0 ≤ fourierTestConstC2 := fourierTestConstC2_pos.le
          have hL5_nn : 0 ≤ L ^ (-(5 : ℝ)) := Real.rpow_nonneg hL0.le _
          have hβL_nn : 0 ≤ β * L + 1 := by nlinarith
          calc fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)) * (β * L + 1)
              ≤ fourierTestConstC2 * (Real.sqrt (2 * M_const) * L) * L ^ (-(5 : ℝ)) * (β * L + 1) := by
                gcongr
            _ = fourierTestConstC2 * Real.sqrt (2 * M_const) * (L ^ (-(5 : ℝ)) * L * (β * L + 1)) := by ring
            _ ≤ fourierTestConstC2 * Real.sqrt (2 * M_const) * ((β + 1) * L⁻¹) := by
                gcongr
            _ = (fourierTestConstC2 * Real.sqrt (2 * M_const) * (β + 1)) * L⁻¹ := by ring
      exact (hlim.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
    have h3_ev : ∀ᶠ L in atTop,
        (fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (M_const * (1 + L)) * Real.exp (-(α / 2) * L) ≤ η / 4 := by
      have hlim : Tendsto (fun L : ℝ => (fourierTestConstC2 / Real.sqrt (2 * Real.pi)) *
          Real.sqrt (M_const * (1 + L)) * Real.exp (-(α / 2) * L)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℝ => L * Real.exp (-(α / 2) * L)) atTop (𝓝 0) := by
          have hb := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hs : Tendsto (fun L : ℝ => (α / 2) * L) atTop atTop := tendsto_id.const_mul_atTop (half_pos hα)
          have hq := (hb.comp hs).div_const (α / 2)
          rw [zero_div] at hq
          exact hq.congr fun L => by dsimp; rw [pow_one]; field_simp [(half_pos hα).ne']
        refine squeeze_zero' ?_ ?_ (by
          have h := h1.const_mul ((fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * M_const))
          rwa [mul_zero] at h)
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
          exact mul_nonneg (mul_nonneg (div_nonneg fourierTestConstC2_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
          have hL0 : 0 < L := by linarith
          have hsq : Real.sqrt (M_const * (1 + L)) ≤ Real.sqrt (2 * M_const) * L := by
            have h1 : Real.sqrt (2 * M_const) * L = Real.sqrt (2 * M_const * L ^ 2) := by
              rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * M_const) (L ^ 2), Real.sqrt_sq hL0.le]
            rw [h1]
            exact Real.sqrt_le_sqrt (by
              calc M_const * (1 + L) ≤ M_const * (2 * L ^ 2) :=
                    mul_le_mul_of_nonneg_left (by nlinarith) hM_const_pos.le
                _ = 2 * M_const * L ^ 2 := by ring)
          have hC : 0 ≤ fourierTestConstC2 / Real.sqrt (2 * Real.pi) := div_nonneg fourierTestConstC2_pos.le (Real.sqrt_nonneg _)
          calc (fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (M_const * (1 + L)) * Real.exp (-(α / 2) * L)
              ≤ (fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * M_const) * L) * Real.exp (-(α / 2) * L) := by gcongr
            _ = (fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * M_const) * (L * Real.exp (-(α / 2) * L)) := by ring
      exact (hlim.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
    have h4_ev : ∀ᶠ L in atTop,
        Real.exp (-((1 - β) / 2) * L) ≤ η / 4 ∧
        (β ^ 2 * Real.exp (-L / 2)) * (M_const * (1 + L)) ≤ η ∧
        Real.sqrt L / L ≤ min ((β - α) / 4) (η * (β ^ 2 - α ^ 2) / (16 * (β + α))) ∧
        1 / (α * L) ≤ η / (16 * Real.pi ^ 2) := by
      have ht1 : Tendsto (fun L : ℝ => Real.exp (-((1 - β) / 2) * L)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos (sub_pos.mpr hβ))))
      have ht2 : Tendsto (fun L : ℝ => (β ^ 2 * Real.exp (-L / 2)) * (M_const * (1 + L))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℝ => (1 + L) * Real.exp (-(1 / 2 : ℝ) * L)) atTop (𝓝 0) := by
          have hb := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hs : Tendsto (fun L : ℝ => (1 / 2 : ℝ) * L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
          have hL_e : Tendsto (fun L : ℝ => L * Real.exp (-(1 / 2 : ℝ) * L)) atTop (𝓝 0) := by
            have hq := (hb.comp hs).div_const (1 / 2 : ℝ)
            rw [zero_div] at hq
            exact hq.congr fun L => by dsimp; rw [pow_one]; ring
          have he : Tendsto (fun L : ℝ => Real.exp (-(1 / 2 : ℝ) * L)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
          simpa using (he.add hL_e).congr fun L => by ring
        simpa using (h1.const_mul (β ^ 2 * M_const)).congr fun L => by rw [show -L / 2 = -(1 / 2 : ℝ) * L by ring]; ring
      have ht3 : Tendsto (fun L : ℝ => Real.sqrt L / L) atTop (𝓝 0) := by
        have h := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        dsimp
        rw [eq_div_iff hL.ne', inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hL).ne', Real.mul_self_sqrt hL.le]
      have ht4 : Tendsto (fun L : ℝ => 1 / (α * L)) atTop (𝓝 0) := by
        have h := tendsto_inv_atTop_zero.const_mul (1 / α)
        rw [mul_zero] at h
        exact h.congr fun L => by ring
      have hba : 0 < β ^ 2 - α ^ 2 := by nlinarith
      have hba_pos : 0 < β + α := by linarith
      filter_upwards [ht1.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity)),
        ht2.eventually (gt_mem_nhds hη_pos),
        ht3.eventually (gt_mem_nhds (lt_min (show (0 : ℝ) < (β - α) / 4 by linarith)
          (div_pos (mul_pos hη_pos hba) (show (0 : ℝ) < 16 * (β + α) by positivity)))),
        ht4.eventually (gt_mem_nhds (show (0 : ℝ) < η / (16 * Real.pi ^ 2) by positivity))] with L h1 h2 h3 h4
      exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    -- Put everything together for sufficiently large L!
    filter_upwards [eventually_gt_atTop (max 4 (4 / (1 - β))), hlam_le1, hinv_c_le, hU_ge,
      h1_ev, h2_ev, h3_ev, h4_ev] with L hL_big hlam1 hinv_c hU h1 h2 h3 ⟨h4a, h4b, h4c, h4d⟩
    have hL4 : 4 < L := lt_of_le_of_lt (le_max_left _ _) hL_big
    have hL_pos : 0 < L := by linarith
    have hP : 0 < Real.exp L - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL_pos)
    let μ := (opt.law (Real.exp L - 1) hP).toFiniteRateInput
    let lam := deriv rayleighCapacity (Real.exp L - 1)
    let c := (optScaleM opt (Real.exp L - 1))⁻¹
    let U := Real.log (1 / lam)
    have hc_pos : 0 < c := inv_pos.mpr (Real.exp_pos _)
    have hinv_c_L : c⁻¹ ≤ M_const * (1 + L) := by
      dsimp only [c]; rw [inv_inv]; exact hinv_c hP
    have hsqrt_inv_c : Real.sqrt c ≤ c * Real.sqrt (M_const * (1 + L)) := by
      have h1' : ∀ x > 0, Real.sqrt x = x * Real.sqrt x⁻¹ := fun x hx => by
        rw [Real.sqrt_inv, ← div_eq_mul_inv]
        exact (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr (Real.mul_self_sqrt hx.le)
      rw [h1' c hc_pos]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinv_c_L) hc_pos.le
    -- Define log-amplitude coordinates and Gaussian-smoothed weights over I_L = [α L + √L, β L - √L]
    let aL := α * L + Real.sqrt L
    let bL := β * L - Real.sqrt L
    have haL_lt_bL : aL < bL := by
      have hsq_le : Real.sqrt L ≤ (β - α) / 4 * L := by
        have := le_trans h4c (min_le_left _ _)
        exact (div_le_iff₀ hL_pos).mp this
      dsimp [aL, bL]; nlinarith
    let coord : Fin (opt.card (Real.exp L - 1)) → ℝ := fun i => -Real.log (μ.r i)
    let weight : Fin (opt.card (Real.exp L - 1)) → ℝ := fun i =>
      μ.p i * ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2))
    -- (A) Lower bound on ∑ weight i = ∫_{I_L} u * g_μ(u) du
    have hLHS_ge : (1 - η) * c * (β ^ 2 - α ^ 2) * L ^ 2 / 2 ≤ ∑ i, weight i := by
      have hsum_eq : ∑ i, weight i =
          ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * ∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2)) := by
        dsimp only [weight]
        have hint_i : ∀ i : Fin (opt.card (Real.exp L - 1)), IntegrableOn
            (fun u => μ.p i * (u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2)))) (Icc aL bL) :=
          fun i => (by fun_prop : Continuous _).integrableOn_Icc
        simp_rw [← integral_const_mul]
        rw [← integral_finset_sum_c Finset.univ fun i _ => hint_i i]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      -- For every u ∈ [aL, bL], g_μ(u) ≥ (1 - η / 2) * c!
      have hg_ge : ∀ u ∈ Icc aL bL, (1 - η / 2) * c ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * ∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2) := by
        intro u hu
        have htest := localized_fourier_test_bound_actual opt hP hlam1 u le_rfl
        dsimp only at htest
        simp_rw [phiT_zero_param] at htest
        have hdiv := div_le_div_of_nonneg_right htest (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).le
        rw [← abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)), ← abs_div, sub_div,
          mul_div_assoc, abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))] at hdiv
        -- Bound the Gaussian reference integral ∫_{Iic U} exp(-(x - u)²/2) dx / √(2π) ≥ 1 - η / 4
        have hu_gap : (1 - β) / 2 * L ≤ U - u := by
          have : u ≤ β * L := le_trans hu.2 (by dsimp [bL]; linarith [Real.sqrt_nonneg L])
          dsimp [U]; linarith
        have hgauss_ref : (1 - η / 4) * c ≤ c * ((∫ x in Iic U, Real.exp (-(x - u) ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
          rw [mul_comm (1 - η / 4) c]
          refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
          have htot : ∫ x : ℝ, Real.exp (-(x - u) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
            have hsh := integral_sub_right_eq_self (μ := volume) (fun v : ℝ => Real.exp (-v ^ 2 / 2)) u
            rw [hsh, show (fun v : ℝ => Real.exp (-v ^ 2 / 2)) = fun v => Real.exp (-(1 / 2 : ℝ) * v ^ 2) by ext v; congr 1; ring,
              integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
          have hint_g : Integrable (fun x : ℝ => Real.exp (-(x - u) ^ 2 / 2)) := by
            have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right u
            exact h1.congr (Eventually.of_forall fun x => by dsimp only; congr 1; ring)
          have hsplit : ∫ x : ℝ, Real.exp (-(x - u) ^ 2 / 2) =
              (∫ x in Iic U, Real.exp (-(x - u) ^ 2 / 2)) + ∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2) := by
            have hdisj : Disjoint (Iic U) (Ioi U) :=
              Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
            rw [← setIntegral_univ, ← Iic_union_Ioi (a := U),
              setIntegral_union hdisj measurableSet_Ioi hint_g.integrableOn hint_g.integrableOn]
          -- Tail bound: for x > U, x - u ≥ (1 - β)/2 * L ≥ 2, so -(x - u)²/2 ≤ -(x - u)!
          have htail : ∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2) ≤ Real.exp (-((1 - β) / 2) * L) := by
            have h2_le : 2 ≤ (1 - β) / 2 * L := by
              have hL_gt : 4 / (1 - β) < L := lt_of_le_of_lt (le_max_right _ _) hL_big
              have h1b : 0 < 1 - β := sub_pos.mpr hβ
              rw [div_lt_iff₀ h1b] at hL_gt; linarith
            have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(x - u))) (Ioi U) := by
              have h1 := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) U).const_mul (Real.exp u)
              exact h1.congr (Eventually.of_forall fun x => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
            have hle1 : ∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2) ≤ ∫ x in Ioi U, Real.exp (-(x - u)) := by
              refine setIntegral_mono_on hint_g.integrableOn hdom measurableSet_Ioi fun x hx => ?_
              apply Real.exp_le_exp.mpr
              have hxu : 2 ≤ x - u := by linarith [Set.mem_Ioi.mp hx]
              have hxu2 : 2 * (x - u) ≤ (x - u) ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hxu (by linarith)
              linarith
            have hval : ∫ x in Ioi U, Real.exp (-(x - u)) = Real.exp (-(U - u)) := by
              have heq : ∀ x ∈ Ioi U, Real.exp (-(x - u)) = Real.exp u * Real.exp ((-1 : ℝ) * x) := fun x _ => by
                rw [← Real.exp_add]; congr 1; ring
              rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
                integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) U]
              simp only [neg_one_mul]
              rw [neg_div_neg_eq, div_one, ← Real.exp_add]; congr 1; ring
            calc ∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2) ≤ Real.exp (-(U - u)) := hle1.trans_eq hval
              _ ≤ Real.exp (-((1 - β) / 2) * L) := Real.exp_le_exp.mpr (by linarith)
          have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.two_le_pi]
          have htail_div : (∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) ≤ η / 4 :=
            (div_le_self (setIntegral_nonneg measurableSet_Ioi fun _ _ => Real.exp_nonneg _) hsqrt_ge1).trans
              (htail.trans h4a)
          have hsum_div : (∫ x in Iic U, Real.exp (-(x - u) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) +
              (∫ x in Ioi U, Real.exp (-(x - u) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) = 1 := by
            rw [← add_div, ← hsplit, htot, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
          linarith
        -- Error term ≤ (η / 4) * c
        have herr_le : fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * 0 - u) / 2) / Real.sqrt (2 * Real.pi) ≤
            (η / 4) * c := by
          have hu_ge : α * L ≤ u := le_trans (by dsimp [aL]; linarith [Real.sqrt_nonneg L]) hu.1
          have hexp : Real.exp ((Real.pi * 0 - u) / 2) ≤ Real.exp (-(α / 2) * L) :=
            Real.exp_le_exp.mpr (by linarith)
          have hC2_nn : 0 ≤ fourierTestConstC2 := fourierTestConstC2_pos.le
          calc fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * 0 - u) / 2) / Real.sqrt (2 * Real.pi)
              ≤ fourierTestConstC2 * (c * Real.sqrt (M_const * (1 + L))) * Real.exp (-(α / 2) * L) / Real.sqrt (2 * Real.pi) := by
                gcongr
            _ = ((fourierTestConstC2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (M_const * (1 + L)) * Real.exp (-(α / 2) * L)) * c := by ring
            _ ≤ (η / 4) * c := mul_le_mul_of_nonneg_right h3 hc_pos.le
        have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * ∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2) =
            (∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by ring
        rw [hrew]
        have hlo := (abs_le.mp (hdiv.trans herr_le)).1
        linarith
      have hI_val : ∫ u in Icc aL bL, u * ((1 - η / 2) * c) = (1 - η / 2) * c * (bL ^ 2 - aL ^ 2) / 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haL_lt_bL.le,
          intervalIntegral.integral_mul_const, integral_id]
        ring
      have hint_lhs : IntegrableOn (fun u => u * ((1 - η / 2) * c)) (Icc aL bL) :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hint_rhs : IntegrableOn (fun u => u * ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2))) (Icc aL bL) :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun u hu =>
        mul_le_mul_of_nonneg_left (hg_ge u hu) (by dsimp [aL] at hu; linarith [mul_pos hα hL_pos, Real.sqrt_nonneg L, hu.1])
      rw [hI_val] at hmono
      have hba_diff : (1 - η) * (β ^ 2 - α ^ 2) * L ^ 2 ≤ (1 - η / 2) * (bL ^ 2 - aL ^ 2) := by
        have h1' : bL ^ 2 - aL ^ 2 = (β ^ 2 - α ^ 2) * L ^ 2 - 2 * (β + α) * L * Real.sqrt L := by
          dsimp [aL, bL]; ring
        have hsq_le : Real.sqrt L ≤ (η * (β ^ 2 - α ^ 2) / (16 * (β + α))) * L :=
          (div_le_iff₀ hL_pos).mp (le_trans h4c (min_le_right _ _))
        have h2' : 2 * (β + α) * L * Real.sqrt L ≤ (η / 8) * (β ^ 2 - α ^ 2) * L ^ 2 := by
          have hba_pos : 0 < β + α := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 2 * (β + α) * L)
          calc 2 * (β + α) * L * Real.sqrt L
              ≤ 2 * (β + α) * L * ((η * (β ^ 2 - α ^ 2) / (16 * (β + α))) * L) := hmul
            _ = (η / 8) * (β ^ 2 - α ^ 2) * L ^ 2 := by field_simp [hba_pos.ne']; ring
        have hba_pos : 0 < β ^ 2 - α ^ 2 := by rw [sq_sub_sq]; exact mul_pos (by linarith) (by linarith)
        have h3' : (1 - η / 8) * ((β ^ 2 - α ^ 2) * L ^ 2) ≤ bL ^ 2 - aL ^ 2 := by linarith
        have h4' : 1 - η ≤ (1 - η / 2) * (1 - η / 8) := by
          have : (1 - η / 2) * (1 - η / 8) - (1 - η) = 3 / 8 * η + η ^ 2 / 16 := by ring
          linarith [sq_nonneg η, hη_pos]
        calc (1 - η) * (β ^ 2 - α ^ 2) * L ^ 2
            = (1 - η) * ((β ^ 2 - α ^ 2) * L ^ 2) := by ring
          _ ≤ ((1 - η / 2) * (1 - η / 8)) * ((β ^ 2 - α ^ 2) * L ^ 2) :=
              mul_le_mul_of_nonneg_right h4' (mul_nonneg hba_pos.le (sq_nonneg L))
          _ = (1 - η / 2) * ((1 - η / 8) * ((β ^ 2 - α ^ 2) * L ^ 2)) := by ring
          _ ≤ (1 - η / 2) * (bL ^ 2 - aL ^ 2) := mul_le_mul_of_nonneg_left h3' (by linarith)
      calc (1 - η) * c * (β ^ 2 - α ^ 2) * L ^ 2 / 2
          = ((1 - η) * (β ^ 2 - α ^ 2) * L ^ 2) * (c / 2) := by ring
        _ ≤ ((1 - η / 2) * (bL ^ 2 - aL ^ 2)) * (c / 2) := mul_le_mul_of_nonneg_right hba_diff (by positivity)
        _ = (1 - η / 2) * c * (bL ^ 2 - aL ^ 2) / 2 := by ring
        _ ≤ ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * ∑ i, μ.p i * Real.exp (-(coord i - u) ^ 2 / 2)) := hmono
    -- (B) Upper bound on each interior atom weight i ≤ (2 π² + η) * c
    have hin : ∀ i ∈ (Finset.univ : Finset (Fin (opt.card (Real.exp L - 1)))),
        α * L < coord i → coord i < β * L → weight i ≤ (2 * Real.pi ^ 2 + η) * c := by
      intro i _ hlo hhi
      -- First bound ∫_{Icc aL bL} u * (2π)^{-1/2} exp(-(x - u)²/2) du ≤ x + 1
      have hgauss_mom : ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2)) ≤
          coord i + 1 :=
        gaussian_moment_le (lt_trans (mul_pos hα hL_pos) hlo)
      -- Now bound μ.p i using Lemma 6 with T = (coord i - 10 * log L) / π!
      let T_i := (coord i - 10 * Real.log L) / Real.pi
      have hlogL_le : 10 * Real.log L / coord i ≤ min (1 / 2) (η / (16 * Real.pi ^ 2)) :=
        (div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)]) (mul_pos hα hL_pos) hlo.le).trans h1
      have hTi_pos : 0 < T_i := by
        have h1' : 10 * Real.log L / coord i ≤ 1 / 2 := le_trans hlogL_le (min_le_left _ _)
        have h2' : 10 * Real.log L ≤ coord i / 2 := by
          have := (div_le_iff₀ (lt_trans (mul_pos hα hL_pos) hlo)).mp h1'; linarith
        exact div_pos (by linarith [mul_pos hα hL_pos]) Real.pi_pos
      have htest := localized_fourier_test_bound_actual opt hP hlam1 (coord i) hTi_pos.le
      dsimp only at htest
      have hp_le_sum : μ.p i ≤ ∑ j, μ.p j * phiT T_i (-Real.log (μ.r j) - coord i) := by
        have hself : μ.p i = μ.p i * phiT T_i (-Real.log (μ.r i) - coord i) := by
          change μ.p i = μ.p i * phiT T_i (-Real.log (μ.r i) - -Real.log (μ.r i))
          rw [sub_self, phiT_zero_arg, mul_one]
        have h1' := Finset.single_le_sum (f := fun j => μ.p j * phiT T_i (-Real.log (μ.r j) - coord i))
          (fun j _ => mul_nonneg (μ.hp_pos j).le (phiT_nonneg _ _)) (Finset.mem_univ i)
        exact hself.le.trans h1'
      have hphi_int_le : ∫ x in Iic U, phiT T_i (x - coord i) ≤ 2 * Real.pi / T_i := by
        obtain ⟨hphi_int, hphi_le⟩ := integral_phiT_le hTi_pos
        have hphi_sh : Integrable (fun x : ℝ => phiT T_i (x - coord i)) := hphi_int.comp_sub_right (coord i)
        calc ∫ x in Iic U, phiT T_i (x - coord i)
            ≤ ∫ x : ℝ, phiT T_i (x - coord i) :=
              setIntegral_le_integral hphi_sh (Eventually.of_forall fun _ => phiT_nonneg _ _)
          _ = ∫ v : ℝ, phiT T_i v := integral_sub_right_eq_self (μ := volume) (phiT T_i) (coord i)
          _ ≤ 2 * Real.pi / T_i := hphi_le
      have hexp_Ti : Real.exp ((Real.pi * T_i - coord i) / 2) = L ^ (-(5 : ℝ)) := by
        have h1' : (Real.pi * T_i - coord i) / 2 = -5 * Real.log L := by
          dsimp [T_i]; field_simp [Real.pi_pos.ne']; ring
        rw [h1', Real.rpow_def_of_pos hL_pos]; congr 1; ring
      have hp_bd : μ.p i ≤ c * (2 * Real.pi / T_i + fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ))) := by
        have hup := (abs_le.mp htest).2
        rw [hexp_Ti] at hup
        have h1' : μ.p i ≤ c * (2 * Real.pi / T_i) + fourierTestConstC2 * Real.sqrt c * L ^ (-(5 : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hphi_int_le hc_pos.le]
        have h2' : fourierTestConstC2 * Real.sqrt c * L ^ (-(5 : ℝ)) ≤
            c * (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ))) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_inv_c (Real.rpow_nonneg hL_pos.le (-(5 : ℝ))))
            fourierTestConstC2_pos.le
          linarith
        linarith
      -- Multiply by (coord i + 1): (coord i + 1) * (2 π / T_i) ≤ (2 π² + 3 η / 4) and remainder ≤ η / 4!
      have hmain_rat : (coord i + 1) * (2 * Real.pi / T_i) ≤ 2 * Real.pi ^ 2 + 3 * η / 4 := by
        have hxi_pos : 0 < coord i := lt_trans (mul_pos hα hL_pos) hlo
        have hden_ge : (1 - min (1 / 2) (η / (16 * Real.pi ^ 2))) * coord i ≤ Real.pi * T_i := by
          have h1' : 10 * Real.log L ≤ min (1 / 2) (η / (16 * Real.pi ^ 2)) * coord i :=
            (div_le_iff₀ hxi_pos).mp hlogL_le
          dsimp [T_i]; rw [mul_div_cancel₀ _ Real.pi_pos.ne']; linarith
        let θ := min (1 / 2) (η / (16 * Real.pi ^ 2))
        have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
        have hθ_eta : θ ≤ η / (16 * Real.pi ^ 2) := min_le_right _ _
        have h1θ_pos : 0 < 1 - θ := by linarith
        have hinv_le : 1 / (1 - θ) ≤ 1 + 2 * θ := by
          rw [div_le_iff₀ h1θ_pos]; nlinarith [le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ η / (16 * Real.pi ^ 2))]
        have h1_xi : 1 / coord i ≤ η / (16 * Real.pi ^ 2) :=
          (one_div_le_one_div_of_le (mul_pos hα hL_pos) hlo.le).trans h4d
        have hrat : (coord i + 1) * (2 * Real.pi / T_i) = (1 + 1 / coord i) * (2 * Real.pi ^ 2) * (coord i / (Real.pi * T_i)) := by
          field_simp [hxi_pos.ne', Real.pi_pos.ne', hTi_pos.ne']
        rw [hrat]
        have hfac : coord i / (Real.pi * T_i) ≤ 1 + 2 * θ := by
          calc coord i / (Real.pi * T_i)
              ≤ coord i / ((1 - θ) * coord i) := div_le_div_of_nonneg_left hxi_pos.le (mul_pos h1θ_pos hxi_pos) hden_ge
            _ = 1 / (1 - θ) := by field_simp [hxi_pos.ne']
            _ ≤ 1 + 2 * θ := hinv_le
        have hprod : (1 + 1 / coord i) * (1 + 2 * θ) ≤ 1 + 3 * η / (8 * Real.pi ^ 2) := by
          have h1xi_nn : 0 ≤ 1 / coord i := by positivity
          have hθ_nn : 0 ≤ θ := le_min (by norm_num) (by positivity)
          have h2θ_le1 : 2 * θ ≤ 1 := by linarith
          have hcross : (1 / coord i) * (2 * θ) ≤ 1 / coord i := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left h2θ_le1 h1xi_nn
          have hexp : (1 + 1 / coord i) * (1 + 2 * θ) = 1 + 1 / coord i + 2 * θ + (1 / coord i) * (2 * θ) := by ring
          have hsum_le : 1 / coord i + 2 * θ + (1 / coord i) * (2 * θ) ≤ 4 * (η / (16 * Real.pi ^ 2)) := by
            linarith [h1_xi, hθ_eta, hcross]
          have h4_le : 4 * (η / (16 * Real.pi ^ 2)) ≤ 3 * η / (8 * Real.pi ^ 2) := by
            have h1' : 4 * (η / (16 * Real.pi ^ 2)) = 2 * η / (8 * Real.pi ^ 2) := by ring
            rw [h1']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        calc (1 + 1 / coord i) * (2 * Real.pi ^ 2) * (coord i / (Real.pi * T_i))
            ≤ (1 + 1 / coord i) * (2 * Real.pi ^ 2) * (1 + 2 * θ) := by gcongr
          _ = (2 * Real.pi ^ 2) * ((1 + 1 / coord i) * (1 + 2 * θ)) := by ring
          _ ≤ (2 * Real.pi ^ 2) * (1 + 3 * η / (8 * Real.pi ^ 2)) := by gcongr
          _ = 2 * Real.pi ^ 2 + 3 * η / 4 := by field_simp [Real.pi_pos.ne']; ring
      have hrem_le : (coord i + 1) * (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ))) ≤ η / 4 := by
        have h1' : coord i + 1 ≤ β * L + 1 := by linarith
        have hC2_nn : 0 ≤ fourierTestConstC2 := fourierTestConstC2_pos.le
        have hL5_nn : 0 ≤ L ^ (-(5 : ℝ)) := Real.rpow_nonneg hL_pos.le _
        calc (coord i + 1) * (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)))
            ≤ (β * L + 1) * (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ))) := by gcongr
          _ = fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)) * (β * L + 1) := by ring
          _ ≤ η / 4 := h2
      calc weight i ≤ μ.p i * (coord i + 1) := mul_le_mul_of_nonneg_left hgauss_mom (μ.hp_pos i).le
        _ ≤ c * (2 * Real.pi / T_i + fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ))) * (coord i + 1) :=
            mul_le_mul_of_nonneg_right hp_bd (by linarith [mul_pos hα hL_pos])
        _ = c * ((coord i + 1) * (2 * Real.pi / T_i) +
              (coord i + 1) * (fourierTestConstC2 * Real.sqrt (M_const * (1 + L)) * L ^ (-(5 : ℝ)))) := by ring
        _ ≤ c * ((2 * Real.pi ^ 2 + 3 * η / 4) + η / 4) := by gcongr
        _ = (2 * Real.pi ^ 2 + η) * c := by ring
    -- (C) Upper bound on exterior atoms ∑_{coord i ∉ (α L, β L)} weight i ≤ η * c * L²
    have hout : ∑ i ∈ Finset.univ.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), weight i ≤
        η * c * L ^ 2 := by
      have hpt : ∀ i ∈ Finset.univ.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)),
          weight i ≤ μ.p i * (η * c * L ^ 2) := by
        intro i hi
        have hnot : ¬ (α * L < coord i ∧ coord i < β * L) := (Finset.mem_filter.mp hi).2
        have hint_le : ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2)) ≤
            β ^ 2 * L ^ 2 * Real.exp (-L / 2) := by
          have hconst : ∫ _u in Icc aL bL, β * L * Real.exp (-L / 2) = (bL - aL) * (β * L * Real.exp (-L / 2)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le haL_lt_bL.le]
          have hint_f : IntegrableOn (fun u : ℝ => u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2))) (Icc aL bL) :=
            (by fun_prop : Continuous _).integrableOn_Icc
          have hint_c : IntegrableOn (fun _u : ℝ => β * L * Real.exp (-L / 2)) (Icc aL bL) :=
            continuous_const.integrableOn_Icc
          have hmono := setIntegral_mono_on hint_f hint_c measurableSet_Icc fun u hu => by
              have hdist : Real.sqrt L ≤ |coord i - u| := by
                by_cases h1' : coord i ≤ α * L
                · rw [abs_of_nonpos (by dsimp [aL] at hu; linarith [hu.1, Real.sqrt_nonneg L])]; dsimp [aL] at hu; linarith [hu.1]
                · push Not at h1'
                  have h2' : β * L ≤ coord i := by by_contra hlt; push Not at hlt; exact hnot ⟨h1', hlt⟩
                  rw [abs_of_nonneg (by dsimp [bL] at hu; linarith [hu.2, Real.sqrt_nonneg L])]; dsimp [bL] at hu; linarith [hu.2]
              have hsq : L ≤ (coord i - u) ^ 2 := by
                have := mul_self_le_mul_self (Real.sqrt_nonneg L) hdist
                rw [Real.mul_self_sqrt hL_pos.le, ← sq, sq_abs] at this; exact this
              have hexp : Real.exp (-(coord i - u) ^ 2 / 2) ≤ Real.exp (-L / 2) :=
                Real.exp_le_exp.mpr (by linarith)
              have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
                rw [inv_le_one_iff₀]; right; rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.two_le_pi]
              have hu_le : u ≤ β * L := le_trans hu.2 (by dsimp [bL]; linarith [Real.sqrt_nonneg L])
              have hu_nn : 0 ≤ u := by dsimp [aL] at hu; linarith [mul_pos hα hL_pos, Real.sqrt_nonneg L, hu.1]
              have hβL_nn : 0 ≤ β * L := by linarith
              calc u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2))
                  ≤ (β * L) * (1 * Real.exp (-L / 2)) := by gcongr
                _ = β * L * Real.exp (-L / 2) := by ring
          rw [hconst] at hmono
          have hlen : bL - aL ≤ β * L := by dsimp [aL, bL]; linarith [mul_pos hα hL_pos, Real.sqrt_nonneg L]
          have hβL_exp_nn : 0 ≤ β * L * Real.exp (-L / 2) := mul_nonneg (mul_nonneg (by linarith) hL_pos.le) (Real.exp_nonneg _)
          calc ∫ u in Icc aL bL, u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(coord i - u) ^ 2 / 2))
              ≤ (bL - aL) * (β * L * Real.exp (-L / 2)) := hmono
            _ ≤ (β * L) * (β * L * Real.exp (-L / 2)) := mul_le_mul_of_nonneg_right hlen hβL_exp_nn
            _ = β ^ 2 * L ^ 2 * Real.exp (-L / 2) := by ring
        have hbd2 : β ^ 2 * L ^ 2 * Real.exp (-L / 2) ≤ η * c * L ^ 2 := by
          have h1' : (β ^ 2 * Real.exp (-L / 2)) * c⁻¹ ≤ η :=
            (mul_le_mul_of_nonneg_left hinv_c_L (by positivity)).trans h4b
          have h2' := mul_le_mul_of_nonneg_right h1' (mul_pos hc_pos (sq_pos_of_pos hL_pos)).le
          have hrew : (β ^ 2 * Real.exp (-L / 2)) * c⁻¹ * (c * L ^ 2) = β ^ 2 * L ^ 2 * Real.exp (-L / 2) := by
            field_simp [hc_pos.ne']
          linarith
        exact mul_le_mul_of_nonneg_left (hint_le.trans hbd2) (μ.hp_pos i).le
      calc ∑ i ∈ Finset.univ.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), weight i
          ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), μ.p i * (η * c * L ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ i ∈ Finset.univ.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), μ.p i) * (η * c * L ^ 2) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ i : Fin (opt.card (Real.exp L - 1)), μ.p i) * (η * c * L ^ 2) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ => (μ.hp_pos i).le) (by positivity)
        _ = η * c * L ^ 2 := by rw [μ.hp_sum, one_mul]
    -- Apply atom_counting_density_step!
    have hstep := atom_counting_density_step Finset.univ coord weight hL_pos hc_pos hη_pos.le hαβ hα.le
      hLHS_ge hin hout
    dsimp only [K_loc, optLogSupportCount]
    rw [dif_pos hP]
    exact hη_good.trans hstep
  exact hinner_body

/-- **Theorem 6 (Actual Optimal Law — Local Support Density and `1 / (4 π²) log²(1 + P)` Lower Bound):**
For the actual optimal input law `opt.law P hP` and support cardinality `opt.card P`:
1. For every `0 ≤ s < q ≤ 1` and `ε > 0`, eventually as `P → ∞` (with `L = log(1 + P)`):
   `(q² - s²) / (4 π²) - ε ≤ optLogSupportCount opt s q (log(1 + P)) P / (log(1 + P))²`.
2. In particular, for every `ε > 0`, eventually as `P → ∞`:
   `1 / (4 π²) - ε ≤ (opt.card P : ℝ) / (Real.log (1 + P)) ^ 2`. -/
theorem theorem_6_actual (opt : CitedOptimalLaw) :
    (∀ s q : ℝ, 0 ≤ s → s < q → q ≤ 1 → ∀ ε > 0, ∀ᶠ P in atTop,
      (q ^ 2 - s ^ 2) / (4 * Real.pi ^ 2) - ε ≤
        (optLogSupportCount opt s q (Real.log (1 + P)) P : ℝ) / (Real.log (1 + P)) ^ 2) ∧
    (∀ ε > 0, ∀ᶠ P in atTop,
      1 / (4 * Real.pi ^ 2) - ε ≤ (opt.card P : ℝ) / (Real.log (1 + P)) ^ 2) := by
  let K_loc : ℝ → ℝ → ℝ → ℕ := fun α β L => optLogSupportCount opt α β L (Real.exp L - 1)
  let K_tot : ℝ → ℕ := fun L => opt.card (Real.exp L - 1)
  have hK_mono : ∀ α₁ β₁ α₂ β₂ L, 0 < L → α₂ ≤ α₁ → β₁ ≤ β₂ → K_loc α₁ β₁ L ≤ K_loc α₂ β₂ L := by
    intro α₁ β₁ α₂ β₂ L hL hα hβ
    have hP : 0 < Real.exp L - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)
    simp only [K_loc, optLogSupportCount, hP, ↓reduceDIte]
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by nlinarith, by nlinarith⟩
  have hK_ge : ∀ L > 0, K_loc 0 1 L ≤ K_tot L := by
    intro L hL
    have hP : 0 < Real.exp L - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)
    simp only [K_loc, K_tot, optLogSupportCount, hP, ↓reduceDIte]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hinner : ∀ α β : ℝ, 0 < α → α < β → β < 1 → ∀ δ > 0, ∀ᶠ L in atTop,
      (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ ≤ (K_loc α β L : ℝ) / L ^ 2 :=
    fun _ _ hα hαβ hβ _ hδ => theorem_6_inner_interval opt hα hαβ hβ hδ
  refine ⟨fun s q hs hsq hq ε hε => ?_, fun ε hε => ?_⟩
  · have hloc := local_support_density_lower_bound hs hsq hq hK_mono
      (fun α β hsα hαβ hβq δ hδ => hinner α β (lt_of_le_of_lt hs hsα) hαβ (lt_of_lt_of_le hβq hq) δ hδ) ε hε
    have hL_top : Tendsto (fun P : ℝ => Real.log (1 + P)) atTop atTop :=
      Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL_top.eventually hloc] with P hP hbd
    have hexp : Real.exp (Real.log (1 + P)) - 1 = P := by rw [Real.exp_log (by linarith)]; ring
    simpa [K_loc, hexp] using hbd
  · have hcard := cardinality_quadratic_log_lower_bound hK_ge hK_mono hinner ε hε
    have hL_top : Tendsto (fun P : ℝ => Real.log (1 + P)) atTop atTop :=
      Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL_top.eventually hcard] with P hP hbd
    have hexp : Real.exp (Real.log (1 + P)) - 1 = P := by rw [Real.exp_log (by linarith)]; ring
    simpa [K_tot, hexp] using hbd

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
