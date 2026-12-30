import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ClosedBoundaryFourier

/-! All finite termwise derivatives of the arbitrary-span Fourier series
on compact subsets of the open gamma strip. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The open gamma strip. -/
def fullFourierOpenStrip : Set ℂ := {z | |z.im| < Real.pi / 2}

/-- The margin to the gamma boundary provides exponential decay in
addition to the boundary power bound. -/
theorem norm_kernel_fourier_term_le_with_margin {ω η : ℝ} (hω : 0 < ω)
    {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : |z.im| ≤ Real.pi / 2 - η) :
    let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) /
      (ω * Real.sqrt ω)
    ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤
      C * |(k : ℝ)| ^ (-(3 / 2) : ℝ) * Real.exp (-(η * (|(k : ℝ)| * ω))) := by
  intro C
  let u := |(k : ℝ)| * ω
  let ν := I * (k : ℂ) * (ω : ℂ)
  let w := (z.re : ℂ) + (((if 0 ≤ k then -(Real.pi / 2) else Real.pi / 2) : ℝ) : ℂ) * I
  have hImag : w.im = if 0 ≤ k then -(Real.pi / 2) else Real.pi / 2 := by
    simp [w, Complex.add_im, Complex.mul_im]
  have hw : w ∈ fullFourierClosedStrip := by
    change |w.im| ≤ Real.pi / 2
    rw [hImag]
    split <;> simp [abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]
  have hRe : (ν * (z - w)).re = -((k : ℝ) * ω * (z.im - w.im)) := by
    simp [ν, Complex.mul_re, Complex.mul_im, Complex.sub_im]
  have hExp : ‖Complex.exp (ν * (z - w))‖ ≤ Real.exp (-(η * u)) := by
    rw [Complex.norm_exp, Real.exp_le_exp, hRe]
    obtain ⟨hLower, hUpper⟩ := abs_le.mp hz
    by_cases hK : 0 ≤ k
    · have hK' : 0 ≤ (k : ℝ) := by exact_mod_cast hK
      rw [hImag, ite_eq_left hK]
      dsimp only [u]
      rw [abs_of_nonneg hK']
      have h : η ≤ z.im - -(Real.pi / 2) := by linarith
      have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hK' hω.le)
      nlinarith only [hh]
    · have hK' : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hK
      rw [hImag, ite_eq_right hK]
      dsimp only [u]
      rw [abs_of_neg hK']
      have h : η ≤ Real.pi / 2 - z.im := by linarith
      have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (neg_nonneg.mpr hK'.le) hω.le)
      nlinarith only [hh]
  have hSplit : ν * z = ν * w + ν * (z - w) := by ring
  change ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (ν * z)‖ ≤ _
  rw [hSplit, Complex.exp_add, ← mul_assoc, norm_mul]
  exact mul_le_mul (norm_kernel_fourier_term_le_full_boundary hω hk hw) hExp (norm_nonneg _)
    (mul_nonneg (by dsimp only [C]; positivity) (Real.rpow_nonneg (abs_nonneg _) _))

/-- An individual harmonic after a finite number of derivatives. -/
def kernelDerivativeTerm (ω : ℝ) (a : ℤ → ℂ) (m : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  if k = 0 then 0 else
    a k * (I * (k : ℂ) * (ω : ℂ)) ^ m *
      (PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z))

/-- The series obtained by differentiating each harmonic the given
number of times. -/
def kernelDerivativeSeries (ω : ℝ) (a : ℤ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, kernelDerivativeTerm ω a m k z

theorem kernelDerivativeSeries_zero (ω : ℝ) (a : ℤ → ℂ) :
    kernelDerivativeSeries ω a 0 = kernelStripSeries ω a := by
  funext z
  simp only [kernelDerivativeSeries, kernelDerivativeTerm, kernelStripSeries, pow_zero, mul_one]

private theorem hasDerivAt_kernelDerivativeTerm (ω : ℝ) (a : ℤ → ℂ)
    (m : ℕ) (k : ℤ) (z : ℂ) :
    HasDerivAt (kernelDerivativeTerm ω a m k) (kernelDerivativeTerm ω a (m + 1) k z) z := by
  by_cases hk : k = 0
  · simp only [kernelDerivativeTerm, hk, ite_true]
    exact hasDerivAt_const z 0
  · simp only [kernelDerivativeTerm, ite_eq_right hk]
    let ν := I * (k : ℂ) * (ω : ℂ)
    convert (((Complex.hasDerivAt_exp (ν * z)).comp z (hasDerivAt_const_mul ν)).const_mul
      (PosMarkov.fourierKernel ((k : ℝ) * ω))).const_mul (a k * ν ^ m) using 1
    · funext y
      simp only [kernelDerivativeTerm, ite_eq_right hk, ν, Function.comp_apply]
    · simp only [pow_succ]
      ring

private theorem pow_mul_exp_neg_le_factorial_div {η u : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (m : ℕ) :
    u ^ m * Real.exp (-(η * u)) ≤ (m.factorial : ℝ) / η ^ m := by
  have hn : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (η * u) (mul_nonneg hη.le hu) m)
  rw [mul_pow] at h
  refine (le_div_iff₀ (pow_pos hη m)).mpr ?_
  calc
    _ = (η ^ m * u ^ m) * Real.exp (-(η * u)) := by ring
    _ ≤ (Real.exp (η * u) * (m.factorial : ℝ)) * Real.exp (-(η * u)) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem norm_kernelDerivativeTerm_majorant {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η)
    (a : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A)
    (m : ℕ) (k : ℤ) (w : ℂ) (hStrip : |w.im| ≤ Real.pi / 2 - η) :
    let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) / (ω * Real.sqrt ω)
    ‖kernelDerivativeTerm ω a m k w‖ ≤ A * C * ((m.factorial : ℝ) / η ^ m) * |(k : ℝ)| ^ (-(3 / 2) : ℝ) := by
  intro C
  let power := fun k : ℤ => |(k : ℝ)| ^ (-(3 / 2) : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  by_cases hk : k = 0
  · rw [kernelDerivativeTerm, ite_eq_left hk, norm_zero]
    positivity
  · let u := |(k : ℝ)| * ω
    have hu : 0 ≤ u := mul_nonneg (abs_nonneg _) hω.le
    have hν : ‖I * (k : ℂ) * (ω : ℂ)‖ = u := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hω, u]
    have hTerm := norm_kernel_fourier_term_le_with_margin hω hk hStrip
    change ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * w)‖ ≤
      C * power k * Real.exp (-(η * u)) at hTerm
    rw [kernelDerivativeTerm, ite_eq_right hk, norm_mul, norm_mul, norm_pow, hν]
    calc
      _ ≤ A * u ^ m * (C * power k * Real.exp (-(η * u))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hu _)) hTerm
          (norm_nonneg _) (mul_nonneg hA (pow_nonneg hu _))
      _ = A * C * (u ^ m * Real.exp (-(η * u))) * power k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_factorial_div hη hu m) (mul_nonneg hA hC))
        (Real.rpow_nonneg (abs_nonneg _) _)

/-- Each differentiated Fourier series is absolutely summable
at every point of the full open strip. -/
theorem summable_kernelDerivativeTerm_of_interior {ω : ℝ} (hω : 0 < ω)
    (a : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A)
    (m : ℕ) {z : ℂ} (hz : z ∈ fullFourierOpenStrip) :
    Summable (fun k => kernelDerivativeTerm ω a m k z) := by
  let η := Real.pi / 2 - |z.im|
  have hη : 0 < η := sub_pos.mpr hz
  have hStrip : |z.im| ≤ Real.pi / 2 - η := by dsimp only [η]; linarith
  let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) / (ω * Real.sqrt ω)
  have hPower := Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  exact Summable.of_norm_bounded (hPower.mul_left (A * C * ((m.factorial : ℝ) / η ^ m)))
    (fun k => norm_kernelDerivativeTerm_majorant hω hη a hA ha m k z hStrip)

/-- Differentiation can be performed term by term at any point of the
open gamma strip, for any positive frequency. -/
theorem hasDerivAt_kernelDerivativeSeries {ω : ℝ} (hω : 0 < ω)
    (a : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A)
    (m : ℕ) {z : ℂ} (hz : z ∈ fullFourierOpenStrip) :
    HasDerivAt (kernelDerivativeSeries ω a m) (kernelDerivativeSeries ω a (m + 1) z) z := by
  let η := (Real.pi / 2 - |z.im|) / 2
  have hη : 0 < η := by
    dsimp only [η]
    exact div_pos (sub_pos.mpr hz) (by norm_num)
  let V : Set ℂ := {w | |w.im| < Real.pi / 2 - η}
  have hOpen : IsOpen V := isOpen_lt Complex.continuous_im.abs continuous_const
  have hZ : z ∈ V := by
    change |z.im| < Real.pi / 2 - η
    dsimp only [η] at hη ⊢
    linarith
  obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp hOpen z hZ
  let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) / (ω * Real.sqrt ω)
  let power := fun k : ℤ => |(k : ℝ)| ^ (-(3 / 2) : ℝ)
  let major := fun (n : ℕ) (k : ℤ) => A * C * ((n.factorial : ℝ) / η ^ n) * power k
  have hPower : Summable power := Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  have hMajor (n : ℕ) : Summable (major n) := hPower.mul_left _
  have hBound (n : ℕ) (k : ℤ) (w : ℂ) (hw : w ∈ Metric.ball z r) :
      ‖kernelDerivativeTerm ω a n k w‖ ≤ major n k :=
    norm_kernelDerivativeTerm_majorant hω hη a hA ha n k w
      (show |w.im| < Real.pi / 2 - η from hSub hw).le
  have hCenter : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hSum : Summable (fun k => kernelDerivativeTerm ω a m k z) :=
    Summable.of_norm_bounded (hMajor m) (fun k => hBound m k z hCenter)
  exact hasDerivAt_tsum_of_isPreconnected (g := kernelDerivativeTerm ω a m)
    (g' := kernelDerivativeTerm ω a (m + 1)) (hMajor (m + 1)) Metric.isOpen_ball
    (convex_ball z r).isPreconnected (fun k w _ => hasDerivAt_kernelDerivativeTerm ω a m k w)
    (fun k w hw => hBound (m + 1) k w hw) hCenter hSum hCenter

end InfoTheory.PaperProofs.MarkovLz78Oscillations
