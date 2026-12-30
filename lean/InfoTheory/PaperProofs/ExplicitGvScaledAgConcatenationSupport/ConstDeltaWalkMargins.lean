import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyCompression
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WeightedFailure
import Lean.Util.CollectAxioms

/-! Uniform scalar control of both constant-distance Cayley-walk tails. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A single admissible moment base dominates the two walk tails, with the
same binomial parameter and logarithmic budget as the manuscript. -/
theorem constDelta_walk_moment_margins {Q : ℕ} (hQ : 2 ≤ Q) {U E Z Zbar V ν : ℝ}
    (hU0 : 0 < U) (hU : U < 5 / 12) (hQU : 16 ≤ (Q : ℝ) * U)
    (hE0 : 0 ≤ E) (hE : E ≤ 2 * ((Q : ℝ) * U)⁻¹)
    (hZ : Z = U * (1 + E)) (hZbar : U * (1 - E) ≤ Zbar) (hZbarZ : Zbar ≤ Z)
    (hV0 : 0 ≤ V) (hV : V ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 2) :
    let M := ((Q : ℝ) * Z - 1) / ((Q : ℝ) - 1)
    let Mbar := ((Q : ℝ) * Zbar - V) / ((Q : ℝ) - 1)
    let β := (1 + 2 * ν) * max M Mbar
    U / 2 ≤ M ∧ U / 2 ≤ Mbar ∧ 0 < β ∧ β < 1 ∧
      q0Param Q β ≤ 2 * ((Q : ℝ) * U)⁻¹ ∧
      Ztilde Q β ≤ (1 + 2 * ν) * U * (1 + 5 * ((Q : ℝ) * U)⁻¹) := by
  intro M Mbar β
  let W := ((Q : ℝ) * U)⁻¹
  let A := 1 + 2 * ν
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith only [hQ2]
  have hQsub : (0 : ℝ) < (Q : ℝ) - 1 := by linarith only [hQ2]
  have hQ16 : (16 : ℝ) ≤ Q := hQU.trans (mul_le_of_le_one_right hQ0.le (hU.trans_le (by norm_num)).le)
  have hW0 : 0 < W := inv_pos.mpr (mul_pos hQ0 hU0)
  have hW : W ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hQU
  have hE8 : E ≤ 1 / 8 := by linarith only [hE, hW]
  have hZlo : U ≤ Z := by rw [hZ]; nlinarith only [mul_nonneg hU0.le hE0]
  have hZhi : Z ≤ 9 / 8 * U := by
    rw [hZ]
    nlinarith only [mul_le_mul_of_nonneg_left hE8 hU0.le]
  have hZ1 : Z ≤ 1 := by linarith only [hZhi, hU]
  have hLower : U / 2 ≤ M := by
    apply (le_div_iff₀ hQsub).mpr
    nlinarith only [hQU, mul_le_mul_of_nonneg_left hZlo hQ0.le, hU0]
  have hLowerBar : U / 2 ≤ Mbar := by
    apply (le_div_iff₀ hQsub).mpr
    have h1 := mul_le_mul_of_nonneg_left hZbar hQ0.le
    have h2 := mul_le_mul_of_nonneg_left hE8 (mul_nonneg hQ0.le hU0.le)
    nlinarith only [hQU, h1, h2, hV, hU0]
  have hUpper : M ≤ Z := by
    apply (div_le_iff₀ hQsub).mpr
    nlinarith only [hZ1]
  have hUpperBar : Mbar ≤ 6 / 5 * U := by
    apply (div_le_iff₀ hQsub).mpr
    have h1 := mul_le_mul_of_nonneg_left (hZbarZ.trans hZhi) hQ0.le
    have h2 := mul_le_mul_of_nonneg_right hQ16 hU0.le
    nlinarith only [h1, h2, hV0]
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hν0]
  have hA2 : A ≤ 2 := by dsimp only [A]; linarith only [hν1]
  have hβLo : U / 2 ≤ β := by
    change U / 2 ≤ A * max M Mbar
    have hMax : U / 2 ≤ max M Mbar := hLower.trans (le_max_left _ _)
    exact hMax.trans (le_mul_of_one_le_left (by linarith only [hMax, hU0]) hA1)
  have hβ0 : 0 < β := (by positivity : 0 < U / 2).trans_le hβLo
  have hβ1 : β < 1 := by
    have hMax : max M Mbar ≤ 6 / 5 * U := max_le (by linarith only [hUpper, hZhi, hU0]) hUpperBar
    change A * max M Mbar < 1
    calc
      _ ≤ A * (6 / 5 * U) := mul_le_mul_of_nonneg_left hMax (zero_le_one.trans hA1)
      _ ≤ 2 * (6 / 5 * U) := mul_le_mul_of_nonneg_right hA2 (by positivity)
      _ < _ := by linarith only [hU]
  have hZβ : β ≤ Ztilde Q β := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hβ1.le) hQ0.le)
  have hD : 0 < (Q : ℝ) * (U / 2) := mul_pos hQ0 (by positivity)
  have hD' : (Q : ℝ) * (U / 2) ≤ (Q : ℝ) * Ztilde Q β :=
    mul_le_mul_of_nonneg_left (hβLo.trans hZβ) hQ0.le
  have hq : q0Param Q β ≤ 2 * W := by
    unfold q0Param
    calc
      _ ≤ 1 / ((Q : ℝ) * Ztilde Q β) := div_le_div_of_nonneg_right (by linarith only [hβ0])
        (hD.trans_le hD').le
      _ ≤ 1 / ((Q : ℝ) * (U / 2)) := one_div_le_one_div_of_le hD hD'
      _ = _ := by dsimp only [W]; field_simp [hQ0.ne', hU0.ne'] <;> ring
  refine ⟨hLower, hLowerBar, hβ0, hβ1, hq, ?_⟩
  have hBarSmall : Mbar ≤ Z + ((Q : ℝ) - 1)⁻¹ := by
    apply (div_le_iff₀ hQsub).mpr
    rw [add_mul, inv_mul_cancel₀ hQsub.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hZbarZ hQ0.le, hV0, hZ1]
  have hInv : ((Q : ℝ) - 1)⁻¹ ≤ 2 * (Q : ℝ)⁻¹ := by
    have hHalf : (Q : ℝ) / 2 ≤ (Q : ℝ) - 1 := by linarith only [hQ2]
    calc ((Q : ℝ) - 1)⁻¹ ≤ ((Q : ℝ) / 2)⁻¹ := inv_anti₀ (div_pos hQ0 (by norm_num)) hHalf
      _ = 2 * (Q : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hBeta : β ≤ A * (Z + 2 * (Q : ℝ)⁻¹) := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA1)
    apply max_le
    · exact hUpper.trans (le_add_of_nonneg_right (by positivity))
    · linarith only [hBarSmall, hInv]
  have hTail : (1 - β) / (Q : ℝ) ≤ (Q : ℝ)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ hβ0.le) hQ0.le
  have hUW : U * W = (Q : ℝ)⁻¹ := by
    dsimp only [W]
    field_simp [hQ0.ne', hU0.ne']
  have hZcost : Z + 3 * (Q : ℝ)⁻¹ ≤ U * (1 + 5 * W) := by
    have hEs := mul_le_mul_of_nonneg_left hE hU0.le
    nlinarith only [hEs, hZ, hUW]
  calc
    Ztilde Q β ≤ A * (Z + 2 * (Q : ℝ)⁻¹) + (Q : ℝ)⁻¹ := add_le_add hBeta hTail
    _ ≤ A * (Z + 3 * (Q : ℝ)⁻¹) := by
      have hInvMul := mul_le_mul_of_nonneg_right hA1 (inv_nonneg.mpr hQ0.le)
      nlinarith only [hInvMul]
    _ ≤ A * (U * (1 + 5 * W)) := mul_le_mul_of_nonneg_left hZcost (zero_le_one.trans hA1)
    _ = _ := by rw [mul_assoc]

/-- The three one-eighth rate costs leave a strict half-gap margin for the
constant-distance walk. The independent case may take zero walk cost. -/
theorem constDelta_log_failure_margin {m : ℕ} (hm : 0 < m)
    {δ s ε u Q ν Zt : ℝ} (hε : 0 < ε) (hs0 : 0 < s) (hs1 : s < 1)
    (hQ : 0 < Q) (hν0 : 0 ≤ ν) (hZt : 0 < Zt)
    (hRate : u * Real.log Q = (m : ℝ) * Real.log 2 * (RGV δ - ε))
    (hTilt : Bdelta δ s ≤ -RGV δ + ε / 8)
    (hν : ν ≤ ε * (m : ℝ) * Real.log 2 / 16)
    (hMass : (Q * UParam m s)⁻¹ ≤ ε * Real.log 2 / 40)
    (hMoment : Zt ≤ (1 + 2 * ν) * UParam m s * (1 + 5 * (Q * UParam m s)⁻¹)) :
    -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log Q + Real.log Zt <
      -(ε / 2 * (m : ℝ)) * Real.log 2 := by
  let U := UParam m s
  let W := (Q * U)⁻¹
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmP : (0 : ℝ) < m := zero_lt_one.trans_le hmR
  have hU : 0 < U := by unfold U UParam; positivity
  have hW : 0 < W := inv_pos.mpr (mul_pos hQ hU)
  have hA : 0 < 1 + 2 * ν := by positivity
  have hB : 0 < 1 + 5 * W := by positivity
  have hTiltLog : -(δ * (m : ℝ)) * Real.log (zParam s) + Real.log U =
      (m : ℝ) * l * Bdelta δ s := by
    have hPlus : 0 < 1 + s := by positivity
    have hMinus : 0 < 1 - s := sub_pos.mpr hs1
    unfold U UParam zParam Bdelta log2
    rw [Real.log_div hMinus.ne' hPlus.ne', Real.log_inv, Real.log_pow]
    field_simp [hl.ne']
    <;> ring
  have hZlog := Real.log_le_log hZt hMoment
  change Real.log Zt ≤ Real.log ((1 + 2 * ν) * U * (1 + 5 * W)) at hZlog
  rw [Real.log_mul (mul_pos hA hU).ne' hB.ne', Real.log_mul hA.ne' hU.ne'] at hZlog
  have hAlog : Real.log (1 + 2 * ν) ≤ ε * (m : ℝ) * l / 8 := by
    linarith only [Real.log_le_sub_one_of_pos hA, hν]
  have hBlog : Real.log (1 + 5 * W) ≤ ε * (m : ℝ) * l / 8 := by
    have h := mul_le_mul_of_nonneg_left hmR (mul_nonneg hε.le hl.le)
    nlinarith only [Real.log_le_sub_one_of_pos hB, hMass, h]
  have hTiltMul := mul_le_mul_of_nonneg_left hTilt (mul_pos hmP hl).le
  have hSlack : 0 < ε * (m : ℝ) * l := mul_pos (mul_pos hε hmP) hl
  nlinarith only [hAlog, hBlog, hZlog, hTiltLog, hTiltMul, hRate, hSlack]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``constDelta_walk_moment_margins, ``constDelta_log_failure_margin] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
