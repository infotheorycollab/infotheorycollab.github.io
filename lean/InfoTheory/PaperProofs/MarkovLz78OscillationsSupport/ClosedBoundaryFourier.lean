import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelStripSeries
import Mathlib.Analysis.PSeries

/-! At arbitrary positive frequency the undifferentiated Fourier series
still converges on the full closed strip, by a three-halves power
majorant. This supplies the boundary values for the half-plane argument. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The full closed strip for the undifferentiated harmonic series. -/
def fullFourierClosedStrip : Set ℂ := {z | |z.im| ≤ Real.pi / 2}

/-- A fixed frequency suffices for a uniform three-halves power bound
for the harmonics on the full closed strip. -/
theorem norm_kernel_fourier_term_le_full_boundary {ω : ℝ} (hω : 0 < ω)
    {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : z ∈ fullFourierClosedStrip) :
    let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) /
      (ω * Real.sqrt ω)
    ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤
      C * |(k : ℝ)| ^ (-(3 / 2) : ℝ) := by
  intro C
  let u := |(k : ℝ)| * ω
  let δ := 1 - Real.exp (-(2 * Real.pi * ω))
  let c := Real.sqrt (2 * Real.pi / δ)
  have hAbs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have habs : 0 < |(k : ℝ)| := zero_lt_one.trans_le hAbs
  have hωu : ω ≤ u := by
    dsimp only [u]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAbs hω.le
  have hu : 0 < u := hω.trans_le hωu
  have hδ : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hSinEq : Real.sinh (Real.pi * u) =
      Real.exp (Real.pi * u) * (1 - Real.exp (-(2 * Real.pi * u))) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
    rw [show Real.pi * u + -(2 * Real.pi * u) = -(Real.pi * u) by ring]
  have hSin : Real.exp (Real.pi * u) * δ / 2 ≤ Real.sinh (Real.pi * u) := by
    rw [hSinEq]
    dsimp only [δ]
    gcongr
  have hMajorDen : 0 < u ^ 3 * (Real.exp (Real.pi * u) * δ / 2) := by positivity
  have hDen : u ^ 3 * (Real.exp (Real.pi * u) * δ / 2) ≤
      u * (1 + u ^ 2) * Real.sinh (Real.pi * u) :=
    mul_le_mul (by nlinarith only [hu.le]) hSin (by positivity)
      (by have := Real.exp_pos (Real.pi * u); positivity)
  have hKernel :
      ‖PosMarkov.fourierKernel ((k : ℝ) * ω)‖ ^ 2 ≤
        Real.pi / (u ^ 3 * (Real.exp (Real.pi * u) * δ / 2)) := by
    rw [← norm_fourierKernel_abs, abs_mul, abs_of_pos hω]
    change ‖PosMarkov.fourierKernel u‖ ^ 2 ≤ _
    rw [PosMarkov.norm_sq_fourierKernel hu.ne']
    exact div_le_div_of_nonneg_left Real.pi_pos.le hMajorDen hDen
  have hExp : ‖Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤ Real.exp (Real.pi * u / 2) := by
    change |z.im| ≤ Real.pi / 2 at hz
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hRe : (I * (k : ℂ) * (ω : ℂ) * z).re = -((k : ℝ) * ω * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hRe]
    calc
      _ ≤ |(k : ℝ) * ω * z.im| := neg_le_abs _
      _ = u * |z.im| := by rw [abs_mul, abs_mul, abs_of_pos hω]
      _ ≤ u * (Real.pi / 2) := mul_le_mul_of_nonneg_left hz hu.le
      _ = _ := by ring
  have hExpSq : Real.exp (Real.pi * u / 2) ^ 2 = Real.exp (Real.pi * u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hBound : ‖PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z)‖ ≤
      c / (u * Real.sqrt u) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [c]; positivity)).mp
    rw [norm_mul, mul_pow]
    calc
      _ ≤ Real.pi / (u ^ 3 * (Real.exp (Real.pi * u) * δ / 2)) * Real.exp (Real.pi * u / 2) ^ 2 :=
        mul_le_mul hKernel ((sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mpr hExp)
          (sq_nonneg _) (by positivity)
      _ = (c / (u * Real.sqrt u)) ^ 2 := by
        rw [hExpSq, div_pow, mul_pow u (Real.sqrt u), Real.sq_sqrt hu.le]
        dsimp only [c]
        rw [Real.sq_sqrt (by positivity)]
        field_simp [hu.ne', hδ.ne', (Real.exp_pos _).ne']
        <;> ring
  have hPower : u ^ (-(3 / 2) : ℝ) = (u * Real.sqrt u)⁻¹ := by
    rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_add hu, Real.rpow_one, Real.sqrt_eq_rpow]
  have hOmegaPower : ω ^ (-(3 / 2) : ℝ) = (ω * Real.sqrt ω)⁻¹ := by
    rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hω.le,
      Real.rpow_add hω, Real.rpow_one, Real.sqrt_eq_rpow]
  refine hBound.trans_eq ?_
  calc
    _ = c * u ^ (-(3 / 2) : ℝ) := by rw [hPower, div_eq_mul_inv]
    _ = C * |(k : ℝ)| ^ (-(3 / 2) : ℝ) := by
      dsimp only [u]
      rw [Real.mul_rpow habs.le hω.le, hOmegaPower]
      dsimp only [C, c, δ]
      ring

/-- For every positive frequency the bounded-amplitude series extends
continuously and stays uniformly bounded on the full gamma strip. -/
theorem kernelStripSeries_full_boundary_bounds {ω : ℝ} (hω : 0 < ω)
    (a : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ z ∈ fullFourierClosedStrip, ‖kernelStripSeries ω a z‖ ≤ B) ∧
      ContinuousOn (kernelStripSeries ω a) fullFourierClosedStrip := by
  let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) / (ω * Real.sqrt ω)
  let power := fun k : ℤ => |(k : ℝ)| ^ (-(3 / 2) : ℝ)
  let major := fun k : ℤ => A * C * power k
  let term := fun (k : ℤ) (z : ℂ) => if k = 0 then 0 else a k *
    (PosMarkov.fourierKernel ((k : ℝ) * ω) * Complex.exp (I * (k : ℂ) * (ω : ℂ) * z))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hPower : Summable power := Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  have hMajor : Summable major := hPower.mul_left _
  have hNonneg (k : ℤ) : 0 ≤ major k :=
    mul_nonneg (mul_nonneg hA hC) (Real.rpow_nonneg (abs_nonneg _) _)
  have hBound (k : ℤ) (z : ℂ) (hz : z ∈ fullFourierClosedStrip) : ‖term k z‖ ≤ major k := by
    by_cases hk : k = 0
    · simp only [term, hk, ite_true, norm_zero]
      exact hNonneg 0
    · simp only [term, ite_eq_right hk, norm_mul (a k)]
      exact (mul_le_mul (ha k) (norm_kernel_fourier_term_le_full_boundary hω hk hz)
        (norm_nonneg _) hA).trans_eq (by
        change A * (C * power k) = A * C * power k
        rw [mul_assoc])
  refine ⟨∑' k, major k, tsum_nonneg hNonneg, fun z hz => ?_, ?_⟩
  · exact tsum_of_norm_bounded hMajor.hasSum (fun k => hBound k z hz)
  · refine continuousOn_tsum (fun k => ?_) hMajor hBound
    by_cases hk : k = 0
    · simp only [term, hk, ite_true]
      exact continuousOn_const
    · simp only [term, ite_eq_right hk]
      fun_prop

/-- Reconstruction on the real line only needs positive frequency, so
the boundary series also identifies the real profiles at arbitrary span. -/
theorem kernelStripSeries_eq_on_real_of_pos {d : ℝ} (hd : 0 < d)
    (a : ℤ → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) {f : ℝ → ℂ}
    (hPer : Function.Periodic f d) (hCont : Continuous f)
    (hCoeff : ∀ k : ℤ, fourierCoeffOn hd f k = if k = 0 then 0 else
      a k * PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))) (x : ℝ) :
    kernelStripSeries (2 * Real.pi / d) a (x : ℂ) = f x := by
  let ω := 2 * Real.pi / d
  let C := Real.sqrt (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * ω)))) / (ω * Real.sqrt ω)
  let power := fun k : ℤ => |(k : ℝ)| ^ (-(3 / 2) : ℝ)
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hZ : (0 : ℂ) ∈ fullFourierClosedStrip := by
    change |(0 : ℂ).im| ≤ Real.pi / 2
    rw [Complex.zero_im, abs_zero]
    positivity
  have hPower : Summable power := Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  have hSum : Summable (fourierCoeffOn hd f) := by
    refine Summable.of_norm_bounded (hPower.mul_left (A * C)) fun k => ?_
    rw [hCoeff]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, norm_zero]
      exact mul_nonneg (mul_nonneg hA hC) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [ite_eq_right hk, norm_mul]
      have hTerm := norm_kernel_fourier_term_le_full_boundary hω hk hZ
      simp only [mul_zero, Complex.exp_zero, mul_one] at hTerm
      exact (mul_le_mul (ha k) hTerm (norm_nonneg _) hA).trans_eq (by
        change A * (C * power k) = A * C * power k
        rw [mul_assoc])
  rw [← (hasSum_fourierCoeffOn_periodic hd hPer hCont hSum x).tsum_eq]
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

end InfoTheory.PaperProofs.MarkovLz78Oscillations
