import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.AddCircle

/-! The Fourier kernel gives uniform analytic profile and derivative
bounds in a strip one inverse frequency inside `|Im z| < π/2`. -/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The closed strip used to bound the extended depth and mark profiles. -/
def kernelClosedStrip (ω : ℝ) : Set ℂ := {z | |z.im| ≤ Real.pi / 2 - 1 / ω}

/-- The corresponding open strip for complex differentiability. -/
def kernelOpenStrip (ω : ℝ) : Set ℂ := {z | |z.im| < Real.pi / 2 - 1 / ω}

private theorem norm_kernel_fourier_term_aux {ω : ℝ} (hω : 1 ≤ ω) {k : ℤ} (hk : k ≠ 0)
    {z : ℂ} (hz : z ∈ kernelClosedStrip ω) :
    ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤
      2 * Real.sqrt Real.pi / ((|(k : ℝ)| * ω) * Real.sqrt (|(k : ℝ)| * ω)) * Real.exp (-|(k : ℝ)|) := by
  let u := |(k : ℝ)| * ω
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hAbs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have huω : ω ≤ u := by simpa only [u, one_mul] using mul_le_mul_of_nonneg_right hAbs hω'.le
  have hKernel : ‖PosMarkov.fourierKernel ((k : ℝ) * ω)‖ ≤
      2 * Real.sqrt Real.pi * fourierKernelEnvelope u := by
    rw [← norm_fourierKernel_abs, abs_mul, abs_of_nonneg hω'.le]
    exact (norm_fourierKernel_sandwich (hω.trans huω)).2
  have hExp : ‖Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤ Real.exp (u * |z.im|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hRe : (I * (k : ℂ) * (ω : ℂ) * z).re = -((k : ℝ) * ω * z.im) := by
      simp [mul_re, mul_im]
    rw [hRe]
    exact (neg_le_abs _).trans_eq (by simp only [u, abs_mul, abs_of_nonneg hω'.le])
  have hExpSum : -(Real.pi * u) / 2 + u * |z.im| ≤ -|(k : ℝ)| := calc
    _ ≤ -(Real.pi * u) / 2 + u * (Real.pi / 2 - 1 / ω) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hz (zero_le_one.trans (hω.trans huω))) _
    _ = _ := by dsimp only [u]; field_simp [hω'.ne']; ring
  rw [norm_mul]
  calc
    _ ≤ (2 * Real.sqrt Real.pi * fourierKernelEnvelope u) * Real.exp (u * |z.im|) :=
      mul_le_mul hKernel hExp (norm_nonneg _) (by unfold fourierKernelEnvelope; positivity)
    _ = (2 * Real.sqrt Real.pi / (u * Real.sqrt u)) * Real.exp (-(Real.pi * u) / 2 + u * |z.im|) := by
      rw [fourierKernelEnvelope, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpSum) (by positivity)

/-- The values and first derivatives of each complex term admit summable
bounds, uniform on the closed strip. -/
theorem norm_kernel_fourier_term_bounds {ω : ℝ} (hω : 1 ≤ ω) {k : ℤ} (hk : k ≠ 0)
    {z : ℂ} (hz : z ∈ kernelClosedStrip ω) :
    let term := PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)
    ‖term‖ ≤ 2 * Real.sqrt Real.pi / (ω * Real.sqrt ω) * Real.exp (-|(k : ℝ)|) ∧
      ‖(I * (k : ℂ) * (ω : ℂ)) * term‖ ≤ 2 * Real.sqrt Real.pi / Real.sqrt ω * Real.exp (-|(k : ℝ)|) := by
  intro term
  let u := |(k : ℝ)| * ω
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hAbs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have huω : ω ≤ u := by simpa only [u, one_mul] using mul_le_mul_of_nonneg_right hAbs hω'.le
  have hu : 0 < u := hω'.trans_le huω
  have hSqrt := Real.sqrt_le_sqrt huω
  have hAux := norm_kernel_fourier_term_aux hω hk hz
  change ‖term‖ ≤ 2 * Real.sqrt Real.pi / (u * Real.sqrt u) * Real.exp (-|(k : ℝ)|) at hAux
  constructor
  · refine hAux.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul huω hSqrt (Real.sqrt_nonneg _) hu.le)
  · have hFactor : ‖I * (k : ℂ) * (ω : ℂ)‖ = u := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hω'.le, u]
    rw [norm_mul, hFactor]
    calc
      _ ≤ u * (2 * Real.sqrt Real.pi / (u * Real.sqrt u) * Real.exp (-|(k : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hAux hu.le
      _ = 2 * Real.sqrt Real.pi / Real.sqrt u * Real.exp (-|(k : ℝ)|) := by
        field_simp [hu.ne', (Real.sqrt_pos.mpr hu).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hω') hSqrt) (Real.exp_nonneg _)

/-- The majorant for the strip series is an absolutely summable
geometric sequence over the signed harmonics. -/
theorem summable_kernelStripSeries_majorant : Summable (fun k : ℤ => Real.exp (-|(k : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · refine Real.summable_exp_neg_nat.congr fun n => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine Real.summable_exp_neg_nat.congr fun n => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- The nonzero harmonics, represented by their analytic complex series. -/
def kernelStripSeries (ω : ℝ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else a k *
    (PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z))

/-- The differentiated nonzero-harmonic series. -/
def kernelStripSeriesDeriv (ω : ℝ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else a k * ((I * (k : ℂ) * (ω : ℂ)) *
    (PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)))

/-- Bounded harmonic amplitudes give uniform strip bounds, continuity
on the closed strip, and the derivative formula in its interior. -/
theorem kernelStripSeries_properties {ω : ℝ} (hω : 1 ≤ ω) (a : ℤ → ℂ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) :
    let C := 2 * Real.sqrt Real.pi * A * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)
    (∀ z ∈ kernelClosedStrip ω, ‖kernelStripSeries ω a z‖ ≤ C / (ω * Real.sqrt ω)) ∧
    (∀ z ∈ kernelClosedStrip ω, ‖kernelStripSeriesDeriv ω a z‖ ≤ C / Real.sqrt ω) ∧
    ContinuousOn (kernelStripSeries ω a) (kernelClosedStrip ω) ∧
    ∀ z ∈ kernelOpenStrip ω, HasDerivAt (kernelStripSeries ω a) (kernelStripSeriesDeriv ω a z) z := by
  intro C
  let ν := fun k : ℤ => I * (k : ℂ) * (ω : ℂ)
  let val := fun k : ℤ => PosMarkov.fourierKernel ((k : ℝ) * ω)
  let term := fun (k : ℤ) (z : ℂ) => if k = 0 then 0 else a k * (val k * Complex.exp (ν k * z))
  let der := fun (k : ℤ) (z : ℂ) => if k = 0 then 0 else a k * (ν k * (val k * Complex.exp (ν k * z)))
  let U := fun k : ℤ => 2 * Real.sqrt Real.pi * A / (ω * Real.sqrt ω) * Real.exp (-|(k : ℝ)|)
  let D := fun k : ℤ => 2 * Real.sqrt Real.pi * A / Real.sqrt ω * Real.exp (-|(k : ℝ)|)
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hDer (k : ℤ) (z : ℂ) : HasDerivAt (term k) (der k z) z := by
    by_cases hk : k = 0
    · simp only [term, der, ite_eq_left hk]
      exact hasDerivAt_const z 0
    · simp only [term, der, ite_eq_right hk]
      convert (((Complex.hasDerivAt_exp (ν k * z)).comp z (hasDerivAt_const_mul (ν k))).const_mul
        (val k)).const_mul (a k) using 1 <;> (try funext y) <;> (try simp only [Function.comp_apply]) <;> ring
  have hB (k : ℤ) (z : ℂ) (hz : z ∈ kernelClosedStrip ω) :
      ‖term k z‖ ≤ U k ∧ ‖der k z‖ ≤ D k := by
    by_cases hk : k = 0
    · simp only [term, der, ite_eq_left hk, norm_zero]
      exact ⟨by dsimp only [U]; positivity, by dsimp only [D]; positivity⟩
    · obtain ⟨hTerm, hDerTerm⟩ := norm_kernel_fourier_term_bounds hω hk hz
      simp only [term, der, ite_eq_right hk, norm_mul (a k)]
      constructor
      · trans A * (2 * Real.sqrt Real.pi / (ω * Real.sqrt ω) * Real.exp (-|(k : ℝ)|))
        · exact mul_le_mul (ha k) hTerm (norm_nonneg _) hA
        · dsimp only [U]; ring_nf; exact le_rfl
      · trans A * (2 * Real.sqrt Real.pi / Real.sqrt ω * Real.exp (-|(k : ℝ)|))
        · exact mul_le_mul (ha k) hDerTerm (norm_nonneg _) hA
        · dsimp only [D]; ring_nf; exact le_rfl
  have hU : Summable U := summable_kernelStripSeries_majorant.mul_left _
  have hD : Summable D := summable_kernelStripSeries_majorant.mul_left _
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · change ‖∑' k, term k z‖ ≤ _
    refine (tsum_of_norm_bounded hU.hasSum (fun k => (hB k z hz).1)).trans_eq ?_
    rw [show (∑' k, U k) = (2 * Real.sqrt Real.pi * A / (ω * Real.sqrt ω)) *
      ∑' k : ℤ, Real.exp (-|(k : ℝ)|) by exact tsum_mul_left]
    dsimp only [C]; ring
  · change ‖∑' k, der k z‖ ≤ _
    refine (tsum_of_norm_bounded hD.hasSum (fun k => (hB k z hz).2)).trans_eq ?_
    rw [show (∑' k, D k) = (2 * Real.sqrt Real.pi * A / Real.sqrt ω) *
      ∑' k : ℤ, Real.exp (-|(k : ℝ)|) by exact tsum_mul_left]
    dsimp only [C]; ring
  · exact continuousOn_tsum (fun k x _ => (hDer k x).continuousAt.continuousWithinAt) hU
      (fun k z hz => (hB k z hz).1)
  · have hopen : IsOpen (kernelOpenStrip ω) := isOpen_lt Complex.continuous_im.abs continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    have hSub : Metric.ball z r ⊆ kernelClosedStrip ω := fun x hx =>
      (show |x.im| < Real.pi / 2 - 1 / ω from hball hx).le
    have hCenter : z ∈ Metric.ball z r := Metric.mem_ball_self hr
    have hSum : Summable (fun k => term k z) :=
      Summable.of_norm_bounded hU (fun k => (hB k z (hSub hCenter)).1)
    exact hasDerivAt_tsum_of_isPreconnected (g := term) (g' := der) hD Metric.isOpen_ball
      (convex_ball z r).isPreconnected (fun k x _ => hDer k x)
      (fun k x hx => (hB k x (hSub hx)).2) hCenter hSum hCenter

/-- The interval coefficients of a continuous periodic function give its
pointwise Fourier expansion whenever they are summable. -/
theorem hasSum_fourierCoeffOn_periodic {d : ℝ} (hd : 0 < d) {f : ℝ → ℂ}
    (hPer : Function.Periodic f d) (hCont : Continuous f)
    (hSum : Summable (fourierCoeffOn hd f)) (x : ℝ) :
    HasSum (fun k => fourierCoeffOn hd f k * fourier k (x : AddCircle d)) (f x) := by
  let _ : Fact (0 < d) := ⟨hd⟩
  have hLiftCont : Continuous (fun y : AddCircle d => hPer.lift y) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous f
    exact hCont
  let F : C(AddCircle d, ℂ) := ⟨hPer.lift, hLiftCont⟩
  have hLift : (F : AddCircle d → ℂ) = AddCircle.liftIoc d 0 f := by
    funext y
    obtain ⟨t, rfl⟩ := (AddCircle.equivIoc d 0).symm.surjective y
    change hPer.lift ((t : ℝ) : AddCircle d) = AddCircle.liftIoc d 0 f ((t : ℝ) : AddCircle d)
    rw [Function.Periodic.lift_coe, AddCircle.liftIoc_coe_apply t.property]
  have hCoeff (n : ℤ) : fourierCoeff F n = fourierCoeffOn hd f n := by
    rw [hLift]
    simpa only [zero_add] using fourierCoeff_liftIoc_eq (T := d) (a := 0) f n
  have hSum' : Summable (fourierCoeff F) := by
    have he : fourierCoeff F = fourierCoeffOn hd f := funext hCoeff
    rwa [he]
  have hF := has_pointwise_sum_fourier_series_of_summable hSum' (x : AddCircle d)
  simp_rw [hCoeff] at hF
  simpa only [smul_eq_mul, F, ContinuousMap.coe_mk, Function.Periodic.lift_coe] using hF

/-- The analytic strip extension agrees on the real axis with a continuous
periodic profile with the supplied nonzero coefficients and zero mean. -/
theorem kernelStripSeries_eq_on_real {d : ℝ} (hd : 0 < d) (hω : 1 ≤ 2 * Real.pi / d)
    (a : ℤ → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) {f : ℝ → ℂ}
    (hPer : Function.Periodic f d) (hCont : Continuous f)
    (hCoeff : ∀ k : ℤ, fourierCoeffOn hd f k = if k = 0 then 0 else
      a k * PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))) (x : ℝ) :
    kernelStripSeries (2 * Real.pi / d) a (x : ℂ) = f x := by
  let ω : ℝ := 2 * Real.pi / d
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hZ : (0 : ℂ) ∈ kernelClosedStrip ω := by
    have hr : 1 / ω ≤ 1 := (div_le_one hω').mpr hω
    change |(0 : ℂ).im| ≤ _
    rw [Complex.zero_im, abs_zero]
    linarith [Real.pi_gt_three]
  have hMajor := summable_kernelStripSeries_majorant.mul_left (2 * Real.sqrt Real.pi * A / (ω * Real.sqrt ω))
  have hs : Summable (fourierCoeffOn hd f) := by
    refine Summable.of_norm_bounded hMajor fun k => ?_
    rw [hCoeff]
    by_cases hk : k = 0
    · simp only [ite_eq_left hk, norm_zero]
      positivity
    · have hkNorm := (norm_kernel_fourier_term_bounds hω hk hZ).1
      simp only [mul_zero, Complex.exp_zero, mul_one] at hkNorm
      rw [ite_eq_right hk, norm_mul]
      refine (mul_le_mul (ha k) hkNorm (norm_nonneg _) hA).trans_eq ?_
      ring
  have hSum := (hasSum_fourierCoeffOn_periodic hd hPer hCont hs x).tsum_eq
  rw [← hSum]
  unfold kernelStripSeries
  apply tsum_congr
  intro k
  have hphase : fourier k (x : AddCircle d) = Complex.exp (I * (k : ℂ) * (ω : ℂ) * (x : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    dsimp only [ω]
    push_cast
    ring
  rw [hCoeff, hphase]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk, zero_mul]
  · simp only [ite_eq_right hk, ← mul_assoc, ω]

/-- Integer harmonics give periodicity of the entire strip series. -/
theorem kernelStripSeries_periodic {d : ℝ} (hd : 0 < d) (a : ℤ → ℂ) :
    Function.Periodic (kernelStripSeries (2 * Real.pi / d) a) (d : ℂ) := by
  intro z
  unfold kernelStripSeries
  apply tsum_congr
  intro k
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hExp : Complex.exp (I * (k : ℂ) * ((2 * Real.pi / d : ℝ) : ℂ) * (d : ℂ)) = 1 := by
    have h : I * (k : ℂ) * ((2 * Real.pi / d : ℝ) : ℂ) * (d : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; field_simp [hd']
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_add, Complex.exp_add, hExp, mul_one]

/-- A finite family of amplitudes with zero total at each harmonic gives
strip extensions with zero total at every point of the closed strip. -/
theorem kernelStripSeries_sum_zero {s : ℕ} {ω A : ℝ} (hω : 1 ≤ ω)
    (a : Fin s → ℤ → ℂ) (hA : 0 ≤ A) (ha : ∀ j k, ‖a j k‖ ≤ A)
    (hSum : ∀ k, ∑ j, a j k = 0) {z : ℂ} (hz : z ∈ kernelClosedStrip ω) :
    (∑ j, kernelStripSeries ω (a j) z) = 0 := by
  let w (k : ℤ) := PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)
  let f (j : Fin s) (k : ℤ) := if k = 0 then 0 else a j k * w k
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hsummable (j : Fin s) : Summable (f j) := by
    refine Summable.of_norm_bounded (summable_kernelStripSeries_majorant.mul_left
      (2 * Real.sqrt Real.pi * A / (ω * Real.sqrt ω))) fun k => ?_
    by_cases hk : k = 0
    · simp only [f, ite_eq_left hk, norm_zero]
      positivity
    · simp only [f, ite_eq_right hk, norm_mul]
      refine (mul_le_mul (ha j k) (norm_kernel_fourier_term_bounds hω hk hz).1 (norm_nonneg _) hA).trans_eq ?_
      ring
  change (∑ j, ∑' k, f j k) = 0
  rw [← Summable.tsum_finsetSum (fun j _ => hsummable j)]
  have hTerm (k : ℤ) : ∑ j, f j k = 0 := by
    by_cases hk : k = 0
    · simp only [f, ite_eq_left hk, Finset.sum_const_zero]
    · simp only [f, ite_eq_right hk, ← Finset.sum_mul, hSum, zero_mul]
  simp only [hTerm, tsum_zero]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
