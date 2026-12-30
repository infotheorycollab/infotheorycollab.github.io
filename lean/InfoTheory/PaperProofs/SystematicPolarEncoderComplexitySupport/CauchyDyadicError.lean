import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.DyadicLevelAssignment
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyCyclicAngles
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyApproximationError
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCircleGrid
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCauchyDisplacement

/-! The exact weighted grid and its full dyadic approximation matrix. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def reedSolomonGridAngle {k : ℕ} (a : Fin k) (shift : ℝ) : ℝ :=
  2 * Real.pi * ((a.val : ℝ) + shift) / k

noncomputable def reedSolomonGridSource {k : ℕ} (a : Fin k) : ℂ :=
  circlePoint (reedSolomonGridAngle a 0)

noncomputable def reedSolomonGridTarget {k : ℕ} (a : Fin k) : ℂ :=
  circlePoint (reedSolomonGridAngle a (1 / 2))

noncomputable def reedSolomonGridCharge {k : ℕ} (a : Fin k) : ℂ :=
  (-2 : ℂ) / (k : ℂ) * reedSolomonGridSource a

private theorem reedSolomonGridCharge_norm {k : ℕ} (a : Fin k) :
    ‖reedSolomonGridCharge a‖ = 2 / k := by
  unfold reedSolomonGridCharge reedSolomonGridSource circlePoint
  rw [norm_mul, norm_div, norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp

/-- Weighting each Cauchy column by its even source point produces the
    actual Fourier-conjugate parity map. -/
theorem reedSolomonGrid_weightedCauchy_eq {k : ℕ} (hk : 0 < k) :
    weightedCauchyMap (reedSolomonGridTarget (k := k)) reedSolomonGridSource reedSolomonGridCharge =
      reedSolomonCyclicMap k (reedSolomonCircleRoot k) := by
  ext a b
  have hξ := reedSolomonCircleRoot_primitive hk
  have hChar : ((2 * k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k ≠ 0 by omega)
  rw [reedSolomon_cyclic_cauchy_entry hk hξ hChar]
  have ha := reedSolomonCircleRoot_odd_point a
  have hb := reedSolomonCircleRoot_even_point b
  rw [ha, hb]
  simp only [weightedCauchyMap, reedSolomonGridCharge, reedSolomonGridSource, reedSolomonGridTarget,
    reedSolomonGridAngle, add_zero, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

noncomputable def dyadicLevelCenter {B D : ℕ} (hB : 0 < B) (j : Fin (D + 1))
    (a : Fin (dyadicLevelBoxes D * B)) : ℂ :=
  circlePoint (cyclicBoxAngle (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a))

private theorem dyadicLevelGrid_radius {B D : ℕ} (hB : 0 < B) (j : Fin (D + 1))
    (a : Fin (dyadicLevelBoxes D * B)) {shift : ℝ} (h₀ : 0 ≤ shift) (h₁ : shift ≤ 1 / 2) :
    |reedSolomonGridAngle a shift -
      cyclicBoxAngle (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a)| ≤
      Real.pi / (dyadicLevelBoxes j.val : ℝ) := by
  let k := dyadicLevelBoxes D * B
  let W := dyadicLevelWidth B D j.val
  let n := dyadicLevelBoxes j.val
  have hW : 0 < W := Nat.mul_pos hB (by positivity)
  have hn : 0 < n := by dsimp [n, dyadicLevelBoxes]; positivity
  have hk : 0 < k := by dsimp [k, dyadicLevelBoxes]; positivity
  have hs : (n : ℝ) * (W : ℝ) = (k : ℝ) := by exact_mod_cast dyadicLevel_size B D j.val (Nat.le_of_lt_succ j.isLt)
  have h₁' : 2 * Real.pi * (((a.val / W : ℕ) : ℝ) * W + (W : ℝ) / 2) / (k : ℝ) =
      cyclicBoxAngle (dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a) := by
    change _ = 2 * Real.pi / (n : ℝ) * (((a.val / W : ℕ) : ℝ) + 1 / 2)
    rw [← hs]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne',
      show (W : ℝ) ≠ 0 by exact_mod_cast hW.ne']
  have h₂' : Real.pi * (W : ℝ) / (k : ℝ) = Real.pi / (n : ℝ) := by
    rw [← hs]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne',
      show (W : ℝ) ≠ 0 by exact_mod_cast hW.ne']
  have h := reedSolomon_box_midpoint_angle hk hW a shift h₀ h₁
  rwa [h₁', h₂'] at h

/-- Square expansions at the assigned level, with exact Cauchy entries
    in the direct leaf near field. -/
noncomputable def reedSolomonDyadicApproximation {B D : ℕ} (p : ℕ) (hB : 0 < B) :
    Matrix (Fin (dyadicLevelBoxes D * B)) (Fin (dyadicLevelBoxes D * B)) ℂ :=
  squareCauchyApproximation p reedSolomonGridTarget reedSolomonGridSource reedSolomonGridCharge
    (dyadicPairLevel hB) (dyadicLevelCenter hB) (dyadicLevelCenter hB)

private theorem dyadicLevelGrid_error {B D : ℕ} (p : ℕ) (hB : 0 < B) (j : Fin (D + 1))
    (a b : Fin (dyadicLevelBoxes D * B)) (h : dyadicPairLevel hB a b = some j) :
    ‖weightedCauchyMap reedSolomonGridTarget reedSolomonGridSource reedSolomonGridCharge a b -
      reedSolomonGridCharge b * squareMultipoleKernel p (dyadicLevelCenter hB j a - dyadicLevelCenter hB j b)
        (reedSolomonGridTarget a - dyadicLevelCenter hB j a)
        (reedSolomonGridSource b - dyadicLevelCenter hB j b)‖ ≤
      5 / (12 * (dyadicLevelWidth B D j.val : ℝ)) * (3 / 5 : ℝ) ^ p := by
  let k := dyadicLevelBoxes D * B
  let W := dyadicLevelWidth B D j.val
  let n := dyadicLevelBoxes j.val
  let aBox := dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) a
  let bBox := dyadicLevelBoxOf hB (Nat.le_of_lt_succ j.isLt) b
  let θ := cyclicBoxAngle aBox
  let ψ := cyclicBoxAngle bBox
  let δ := reedSolomonGridAngle a (1 / 2) - θ
  let η := reedSolomonGridAngle b 0 - ψ
  have hW : 0 < W := Nat.mul_pos hB (by positivity)
  have hn : 0 < n := by dsimp [n, dyadicLevelBoxes]; positivity
  have hk : 0 < k := by dsimp [k, dyadicLevelBoxes]; positivity
  have hs : (n : ℝ) * (W : ℝ) = (k : ℝ) := by exact_mod_cast dyadicLevel_size B D j.val (Nat.le_of_lt_succ j.isLt)
  have hRadius : Real.pi * (W : ℝ) / (k : ℝ) = Real.pi / (n : ℝ) := by
    rw [← hs]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne',
      show (W : ℝ) ≠ 0 by exact_mod_cast hW.ne']
  have hFar : ¬cyclicBoxesNear aBox bBox :=
    dyadicLevelInteraction_separated j.val ((dyadicPairLevel_eq_some hB a b j).mp h)
  obtain ⟨φ,hTurn,hSep,hAngle⟩ := cyclicBox_separated_angle aBox bBox hFar
  have hδ : |δ| ≤ Real.pi * (W : ℝ) / (k : ℝ) := by
    rw [hRadius]
    exact dyadicLevelGrid_radius hB j a (by norm_num) (by norm_num)
  have hη : |η| ≤ Real.pi * (W : ℝ) / (k : ℝ) := by
    rw [hRadius]
    exact dyadicLevelGrid_radius hB j b (by norm_num) (by norm_num)
  have hSep' : 6 * (Real.pi * (W : ℝ) / (k : ℝ)) ≤ |θ - φ| := by
    rw [hRadius]
    exact hSep
  have hEntry := squareMultipole_well_separated_error p (by exact_mod_cast hk)
    (by exact_mod_cast hW) θ φ δ η (reedSolomonGridCharge b)
    hδ hη hSep' hAngle (reedSolomonGridCharge_norm b).le
  dsimp only at hEntry
  rw [hTurn η, show circlePoint φ = circlePoint ψ by simpa [ψ] using hTurn 0] at hEntry
  have ha : circlePoint (θ + δ) = reedSolomonGridTarget a := by
    unfold reedSolomonGridTarget
    rw [show θ + δ = reedSolomonGridAngle a (1 / 2) by dsimp [δ]; ring]
  have hb : circlePoint (ψ + η) = reedSolomonGridSource b := by
    unfold reedSolomonGridSource
    rw [show ψ + η = reedSolomonGridAngle b 0 by dsimp [η]; ring]
  change ‖reedSolomonGridCharge b * ((circlePoint θ - circlePoint ψ +
    (circlePoint (θ + δ) - circlePoint θ) - (circlePoint (ψ + η) - circlePoint ψ))⁻¹ -
      squareMultipoleKernel p (circlePoint θ - circlePoint ψ)
        (circlePoint (θ + δ) - circlePoint θ) (circlePoint (ψ + η) - circlePoint ψ))‖ ≤ _ at hEntry
  rw [ha, hb, show circlePoint θ - circlePoint ψ + (reedSolomonGridTarget a - circlePoint θ) -
      (reedSolomonGridSource b - circlePoint ψ) = reedSolomonGridTarget a - reedSolomonGridSource b by ring,
    mul_sub] at hEntry
  exact hEntry

/-- The dyadic approximation of the actual systematic complex RS map has the
    advertised operator error for a hierarchy with at most m levels. -/
theorem reedSolomonDyadicApproximation_operator_error {B D : ℕ} (p m : ℕ) (hB : 0 < B)
    (hLevels : D + 1 ≤ m) :
    ‖reedSolomonCyclicMap (dyadicLevelBoxes D * B) (reedSolomonCircleRoot (dyadicLevelBoxes D * B)) -
      reedSolomonDyadicApproximation p hB‖ ≤ 3 * (m : ℝ) * (3 / 5 : ℝ) ^ p := by
  have hk : 0 < dyadicLevelBoxes D * B := by unfold dyadicLevelBoxes; positivity
  rw [← reedSolomonGrid_weightedCauchy_eq hk, reedSolomonDyadicApproximation]
  apply squareCauchyApproximation_operator_error p m _ _ _ _ _ _
    (fun j => dyadicLevelWidth B D j.val)
  · intro j
    unfold dyadicLevelWidth
    positivity
  · simpa using hLevels
  · exact fun j a => dyadicPairLevel_row_card_le hB a j
  · exact fun j b => dyadicPairLevel_col_card_le hB b j
  · exact dyadicLevelGrid_error p hB

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
