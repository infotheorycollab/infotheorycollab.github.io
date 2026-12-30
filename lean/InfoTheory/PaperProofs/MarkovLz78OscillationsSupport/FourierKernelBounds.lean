import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit upper and lower envelopes for the Fourier kernel at the
large nonzero frequencies used in the complex strip argument. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Removing the main exponential factor leaves the inverse three-halves
power of the frequency. We use `u * sqrt u` for its denominator. -/
def fourierKernelEnvelope (u : ℝ) : ℝ := Real.exp (-(Real.pi * u) / 2) / (u * Real.sqrt u)

private theorem fourierKernelEnvelope_sq {u : ℝ} (hu : 0 ≤ u) :
    fourierKernelEnvelope u ^ 2 = Real.exp (-(Real.pi * u)) / u ^ 3 := by
  have hExp : Real.exp (-(Real.pi * u) / 2) ^ 2 = Real.exp (-(Real.pi * u)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [fourierKernelEnvelope, div_pow, mul_pow, Real.sq_sqrt hu, hExp]
  congr 1

/-- At frequencies at least one, the positive-argument envelope has
explicit constants. -/
theorem norm_fourierKernel_sandwich {u : ℝ} (hu : 1 ≤ u) :
    Real.sqrt Real.pi * fourierKernelEnvelope u ≤ ‖PosMarkov.fourierKernel u‖ ∧
      ‖PosMarkov.fourierKernel u‖ ≤ 2 * Real.sqrt Real.pi * fourierKernelEnvelope u := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have ht : 1 ≤ Real.pi * u := calc
    1 ≤ Real.pi := le_of_lt (by linarith [Real.pi_gt_three])
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have hBig : 2 ≤ Real.exp (Real.pi * u) := (by linarith : 2 ≤ Real.pi * u + 1).trans (Real.add_one_le_exp _)
  have hNeg : Real.exp (-(Real.pi * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsinh₁ : Real.exp (Real.pi * u) / 4 ≤ Real.sinh (Real.pi * u) := by
    rw [Real.sinh_eq]
    linarith
  have hsinh₂ : Real.sinh (Real.pi * u) ≤ Real.exp (Real.pi * u) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(Real.pi * u))]
  have hsinh_pos : 0 < Real.sinh (Real.pi * u) :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) hsinh₁
  have hu₁ : u ^ 3 ≤ u * (1 + u ^ 2) := by linarith only [hu'.le]
  have hu₂ : u * (1 + u ^ 2) ≤ 2 * u ^ 3 := by
    have hs : 1 ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left hs hu'.le]
  have hDen₁ : u ^ 3 * (Real.exp (Real.pi * u) / 4) ≤
      u * (1 + u ^ 2) * Real.sinh (Real.pi * u) :=
    mul_le_mul hu₁ hsinh₁ (by positivity) (by positivity)
  have hDen₂ : u * (1 + u ^ 2) * Real.sinh (Real.pi * u) ≤ u ^ 3 * Real.exp (Real.pi * u) := by
    have h := mul_le_mul hu₂ hsinh₂ hsinh_pos.le (by positivity : (0 : ℝ) ≤ 2 * u ^ 3)
    linarith only [h]
  have hEnv : 0 ≤ fourierKernelEnvelope u := by unfold fourierKernelEnvelope; positivity
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hEnv) (norm_nonneg _)).1
    rw [PosMarkov.norm_sq_fourierKernel hu'.ne']
    calc
      _ = Real.pi / (u ^ 3 * Real.exp (Real.pi * u)) := by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, fourierKernelEnvelope_sq hu'.le, Real.exp_neg]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hDen₂
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Real.pi * _)).1
    rw [PosMarkov.norm_sq_fourierKernel hu'.ne']
    calc
      _ ≤ Real.pi / (u ^ 3 * (Real.exp (Real.pi * u) / 4)) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hDen₁
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, fourierKernelEnvelope_sq hu'.le, Real.exp_neg]
        ring

/-- The modulus of the Fourier kernel is even, so the envelope depends
only on the absolute frequency. -/
theorem norm_fourierKernel_abs (u : ℝ) : ‖PosMarkov.fourierKernel |u|‖ = ‖PosMarkov.fourierKernel u‖ := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_neg h]
  have hDen : (-u) * (1 + u ^ 2) * (-Real.sinh (Real.pi * u)) =
      u * (1 + u ^ 2) * Real.sinh (Real.pi * u) := by ring
  have hSq : ‖PosMarkov.fourierKernel (-u)‖ ^ 2 = ‖PosMarkov.fourierKernel u‖ ^ 2 := by
    rw [PosMarkov.norm_sq_fourierKernel h.ne, PosMarkov.norm_sq_fourierKernel (neg_ne_zero.mpr h.ne),
      neg_sq, mul_neg, Real.sinh_neg, hDen]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hSq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hSq.ge)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
