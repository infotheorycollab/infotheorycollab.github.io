import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform auxiliary-information variation away from the channel endpoints -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private theorem binaryEntropy_lipschitz_three {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) (hy : y ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) :
    |binaryEntropy y - binaryEntropy x| ≤ 3 * |y - x| := by
  have hOpen {t : ℝ} (ht : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD (t : ℝ) (ht : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) : DifferentiableAt ℝ binaryEntropy t :=
    (hasDerivAt_binaryEntropy (hOpen ht).1 (hOpen ht).2).differentiableAt
  have hBound (t : ℝ) (ht : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) : ‖deriv binaryEntropy t‖ ≤ 3 := by
    have ht' := hOpen ht
    have hL : (1 / 8 : ℝ) ≤ (1 - t) / t := (le_div_iff₀ ht'.1).mpr (by linarith [ht.2])
    have hU : (1 - t) / t ≤ 8 := (div_le_iff₀ ht'.1).mpr (by linarith [ht.1])
    have hLogL := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 8) hL
    have hLogU := Real.log_le_log (div_pos (sub_pos.mpr ht'.2) ht'.1) hU
    have hEight : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hEighth : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by rw [one_div, Real.log_inv, hEight]
    rw [hEighth] at hLogL
    rw [hEight] at hLogU
    rw [(hasDerivAt_binaryEntropy ht'.1 ht'.2).deriv, Real.norm_eq_abs, log2, abs_le]
    have hl := Real.log_pos one_lt_two
    exact ⟨(le_div_iff₀ hl).mpr (by linarith only [hLogL]), (div_le_iff₀ hl).mpr hLogU⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hD hBound (convex_Icc _ _) hx hy

/-- A uniform row error of `ε` in the interior channel range changes the
auxiliary mutual information curve by at most `6ε` at every prior. -/
theorem auxiliaryInfo_distance_le (a b a' b' ε : ℝ)
    (ha : a ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) (hb : b ∈ Set.Icc (1 / 8 : ℝ) (7 / 8))
    (ha' : a' ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) (hb' : b' ∈ Set.Icc (1 / 8 : ℝ) (7 / 8))
    (hA : |a' - a| ≤ ε) (hB : |b' - b| ≤ ε) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |auxiliaryInfo a' b' t - auxiliaryInfo a b t| ≤ 6 * ε := by
  let q := (1 - t) * a + t * b
  let q' := (1 - t) * a' + t * b'
  have htc : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hq : q ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := convex_Icc _ _ ha hb htc ht.1 (by ring)
  have hq' : q' ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := convex_Icc _ _ ha' hb' htc ht.1 (by ring)
  have hBlend (x y e : ℝ) (hx : |x| ≤ e) (hy : |y| ≤ e) : |(1 - t) * x + t * y| ≤ e := calc
    _ ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
    _ = (1 - t) * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg htc, abs_of_nonneg ht.1]
    _ ≤ (1 - t) * e + t * e := add_le_add (mul_le_mul_of_nonneg_left hx htc) (mul_le_mul_of_nonneg_left hy ht.1)
    _ = e := by ring
  have hBlendRows : |q' - q| ≤ ε := by
    rw [show q' - q = (1 - t) * (a' - a) + t * (b' - b) by dsimp only [q, q']; ring]
    exact hBlend _ _ ε hA hB
  have hqH := (binaryEntropy_lipschitz_three hq hq').trans (mul_le_mul_of_nonneg_left hBlendRows (by norm_num))
  have haH := (binaryEntropy_lipschitz_three ha ha').trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hbH := (binaryEntropy_lipschitz_three hb hb').trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hCond := hBlend _ _ (3 * ε) haH hbH
  have hEq : auxiliaryInfo a' b' t - auxiliaryInfo a b t =
      (binaryEntropy q' - binaryEntropy q) -
        ((1 - t) * (binaryEntropy a' - binaryEntropy a) + t * (binaryEntropy b' - binaryEntropy b)) := by
    unfold auxiliaryInfo
    dsimp only [q, q']
    ring
  rw [hEq]
  have hTri := abs_sub_le (binaryEntropy q' - binaryEntropy q) (0 : ℝ)
    ((1 - t) * (binaryEntropy a' - binaryEntropy a) + t * (binaryEntropy b' - binaryEntropy b))
  simp only [sub_zero, zero_sub, abs_neg] at hTri
  exact hTri.trans ((add_le_add hqH hCond).trans_eq (by ring))

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_distance_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The auxiliary-information variation theorem depends on disallowed axioms: {extra}"
