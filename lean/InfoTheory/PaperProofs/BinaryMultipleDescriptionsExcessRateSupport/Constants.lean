import Mathlib

/-!
# Constants of the binary multiple-description stability paper

`s = √2 - 1`, `k = 1/√2`, `q = 1 - k`, `b₀ = q/2`, `K = 1/(ln 2 · q²)`, `κ = (1 - s²)·arsinh 1`,
and the exact identities in `ℚ(√2)` used throughout (Section II-C and Appendix C of the paper).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- `s = √2 - 1`. -/
noncomputable def sC : ℝ := Real.sqrt 2 - 1
/-- `k = 1/√2`. -/
noncomputable def kC : ℝ := 1 / Real.sqrt 2
/-- `q = 1 - k`. -/
noncomputable def qC : ℝ := 1 - kC
/-- `b₀ = q/2`. -/
noncomputable def b0C : ℝ := qC / 2
/-- `K = 1/(ln 2 · q²)`. -/
noncomputable def KC : ℝ := 1 / (Real.log 2 * qC ^ 2)
/-- `κ = (1 - s²) arsinh 1`. -/
noncomputable def kappaC : ℝ := (1 - sC ^ 2) * Real.arsinh 1

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_pos : 0 < Real.sqrt 2 := by positivity
lemma sqrt2_gt : (1.41421 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt2_lt : Real.sqrt 2 < 1.41422 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma kC_eq : kC = Real.sqrt 2 / 2 := by
  unfold kC; field_simp; rw [sqrt2_sq]

lemma one_sub_s_sq : 1 - sC ^ 2 = 2 * sC := by
  unfold sC; nlinarith [sqrt2_sq]
lemma k_one_add_s : kC * (1 + sC) = 1 := by
  rw [kC_eq]; unfold sC; nlinarith [sqrt2_sq]
lemma one_sub_two_q : 1 - 2 * qC = sC := by
  unfold qC sC; rw [kC_eq]; ring
lemma two_q_one_sub_q : 2 * qC * (1 - qC) = sC := by
  unfold qC sC; rw [kC_eq]; nlinarith [sqrt2_sq]
lemma one_sub_q_sq : (1 - qC) ^ 2 = 1 / 2 := by
  unfold qC; rw [kC_eq]; nlinarith [sqrt2_sq]
lemma s_sq_eq : sC ^ 2 = 2 * qC ^ 2 := by
  unfold qC sC; rw [kC_eq]; nlinarith [sqrt2_sq]
lemma half_sub_s_sub_q_sq : 1 / 2 - sC - qC ^ 2 = 0 := by
  unfold qC sC; rw [kC_eq]; nlinarith [sqrt2_sq]
lemma four_q_identity : -1 + 4 * qC + 2 * qC * sC = sC := by
  unfold qC sC; rw [kC_eq]; nlinarith [sqrt2_sq]

lemma sC_pos : 0 < sC := by unfold sC; linarith [sqrt2_gt]
lemma sC_bounds : 0.41421 < sC ∧ sC < 0.41422 := by
  unfold sC; constructor <;> linarith [sqrt2_gt, sqrt2_lt]
lemma kC_bounds : 0.707105 < kC ∧ kC < 0.70711 := by
  rw [kC_eq]; constructor <;> linarith [sqrt2_gt, sqrt2_lt]
lemma kC_pos : 0 < kC := by linarith [kC_bounds.1]
lemma kC_lt_one : kC < 1 := by linarith [kC_bounds.2]
lemma qC_pos : 0 < qC := by unfold qC; linarith [kC_bounds.2]
lemma b0C_pos : 0 < b0C := by unfold b0C; linarith [qC_pos]
lemma b0C_eq : b0C = (1 - kC) / 2 := rfl

/-- The cubic identity behind the transport lemma:
`k r² + (1 - k r)(1 - r²)/2 = s + (k/2)(r - s)²(1 + r + s)`. -/
lemma transport_cubic (r : ℝ) :
    kC * r ^ 2 + (1 - kC * r) * (1 - r ^ 2) / 2
      = sC + kC / 2 * (r - sC) ^ 2 * (1 + r + sC) := by
  rw [kC_eq]; unfold sC
  have ht := sqrt2_sq
  linear_combination (-(3 / 4) + 1 / 2 * Real.sqrt 2 - 1 / 4 * Real.sqrt 2 ^ 2
    + 1 / 4 * r * Real.sqrt 2 + 1 / 4 * r ^ 2) * ht

/-- `artanh s = ½ arsinh 1`, i.e. `½ log((1+s)/(1-s)) = ½ log(1+√2)`. -/
lemma log_ratio_s : Real.log ((1 + sC) / (1 - sC)) = Real.arsinh 1 := by
  have h1 : (1 + sC) / (1 - sC) = 1 + Real.sqrt 2 := by
    unfold sC
    have hne : (1 - (Real.sqrt 2 - 1)) ≠ 0 := by nlinarith [sqrt2_lt]
    field_simp
    nlinarith [sqrt2_sq]
  rw [h1, Real.arsinh]
  congr 1
  norm_num

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
