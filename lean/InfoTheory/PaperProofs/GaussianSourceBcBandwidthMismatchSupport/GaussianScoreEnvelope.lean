import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodEnvelope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A uniform Gaussian envelope including the squared likelihood residual. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_eq gd_pos pk sqn sqn_smul)

/-- A Gaussian likelihood absorbs the square of any coordinate of its residual
while retaining Gaussian decay in the observation. -/
theorem gaussianLikelihood_residualSq_le_exp_envelope {d : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (y z : Fin d → ℝ) (i : Fin d) :
    (1 + (y i - z i) ^ 2) * gd 1 (y - z) ≤
      4 * Real.exp (pk d 1) * Real.exp (-(ε / 4) * sqn y) *
        Real.exp ((ε / (4 * (1 - ε))) * sqn z) := by
  let a := (Real.sqrt 2)⁻¹
  let w := y - z
  have ha : a ^ 2 = 1 / 2 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hCoord : (y i - z i) ^ 2 ≤ sqn w :=
    Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  have hPoly : 1 + (y i - z i) ^ 2 ≤ 4 * Real.exp (sqn w / 4) := by
    linarith only [hCoord, Real.add_one_le_exp (sqn w / 4)]
  have hHalf : Real.exp (sqn w / 4) * gd 1 w = gd 1 (a • y - a • z) := by
    rw [← smul_sub, gd_eq zero_lt_one, gd_eq zero_lt_one, ← Real.exp_add, sqn_smul, ha]
    congr 1
    change sqn w / 4 + (pk d 1 - sqn w / (2 * 1)) =
      pk d 1 - (1 / 2 * sqn w) / (2 * 1)
    ring
  have hEnv := gaussianLikelihood_le_exp_envelope hε hε₁ (a • y) (a • z)
  rw [sqn_smul, sqn_smul, ha] at hEnv
  have hCoefficient : ε / (2 * (1 - ε)) * (1 / 2 * sqn z) =
      ε / (4 * (1 - ε)) * sqn z := by
    field_simp [ne_of_gt (sub_pos.mpr hε₁)]
    <;> ring
  rw [hCoefficient] at hEnv
  have hDecay : -(ε / 2) * (1 / 2 * sqn y) = -(ε / 4) * sqn y := by ring
  rw [hDecay] at hEnv
  calc
    _ ≤ (4 * Real.exp (sqn w / 4)) * gd 1 w :=
      mul_le_mul_of_nonneg_right hPoly (gd_pos zero_lt_one _).le
    _ = 4 * gd 1 (a • y - a • z) := by rw [mul_assoc, hHalf]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hEnv (by norm_num : 0 ≤ (4 : ℝ))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
