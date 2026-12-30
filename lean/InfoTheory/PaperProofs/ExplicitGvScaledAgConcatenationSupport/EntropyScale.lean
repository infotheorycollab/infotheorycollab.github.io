import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MomentOrder
import Lean.Util.CollectAxioms

/-! Explicit quadratic and quartic bounds for the entropy deficit near balance. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Entropy deficit in nats for the binary law with balance parameter `b`. -/
noncomputable def balanceDeficit (b : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1 - b) / 2)

theorem hasDerivAt_balanceDeficit {b : ℝ} (hblo : -1 < b) (hbhi : b < 1) :
    HasDerivAt balanceDeficit (thetaParam b / 2) b := by
  let p := (1 - b) / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have h_affine : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) b := by
    simpa using ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).div_const (2 : ℝ)
  have h_entropy : HasDerivAt Real.binEntropy (Real.log (1 - p) - Real.log p) p := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hp0.ne' hp1.ne).hasDerivAt
  have h_ratio : (1 - p) / p = (1 + b) / (1 - b) := by
    dsimp [p]
    field_simp [show 1 - b ≠ 0 by linarith]
    <;> ring
  have h_theta : thetaParam b = Real.log (1 - p) - Real.log p := by
    rw [thetaParam, zParam, one_div_div, ← Real.log_div (sub_pos.mpr hp1).ne' hp0.ne', h_ratio]
  rw [h_theta]
  have hd := (hasDerivAt_const b (Real.log 2)).sub (h_entropy.comp b h_affine)
  convert hd using 1
  · funext y
    rfl
  · ring

/-- Quantitative form of the quadratic entropy expansion. The quartic error is uniform
for balance parameters between zero and one half. -/
theorem balanceDeficit_quadratic {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    b ^ 2 / 2 ≤ balanceDeficit b ∧ balanceDeficit b ≤ b ^ 2 / 2 + b ^ 4 / 9 := by
  let lower (t : ℝ) := balanceDeficit t - t ^ 2 / 2
  let upper (t : ℝ) := t ^ 2 / 2 + t ^ 4 / 9 - balanceDeficit t
  have hD0 : balanceDeficit 0 = 0 := by simp [balanceDeficit, one_div]
  have hLowerDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt lower (thetaParam t / 2 - t) t := by
    have hd := (hasDerivAt_balanceDeficit (show -1 < t by linarith [ht.1])
      (show t < 1 by linarith [ht.2])).sub (((hasDerivAt_id t).pow 2).div_const 2)
    convert hd using 1
    · funext y
      rfl
    · norm_num
      <;> ring
  have hUpperDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt upper (t + (4 / 9 : ℝ) * t ^ 3 - thetaParam t / 2) t := by
    have hd := ((((hasDerivAt_id t).pow 2).div_const 2).add
      (((hasDerivAt_id t).pow 4).div_const 9)).sub
      (hasDerivAt_balanceDeficit (show -1 < t by linarith [ht.1])
        (show t < 1 by linarith [ht.2]))
    convert hd using 1
    · funext y
      rfl
    · norm_num
      <;> ring
  have hmonoLow := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun t ht => (hLowerDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hLowerDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hLowerDeriv t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      linarith only [(thetaParam_bounds ht.1 (by linarith [ht.2])).1])
  have hmonoUp := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun t ht => (hUpperDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hUpperDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hUpperDeriv t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      have hsq : t ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0 ≤ 1 / 2 + t by linarith [ht.1])]
      have hden : 0 < 3 * (1 - t ^ 2) := by linarith
      have hfrac : 2 * t ^ 3 / (3 * (1 - t ^ 2)) ≤ (8 / 9 : ℝ) * t ^ 3 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [mul_le_mul_of_nonneg_right hsq (pow_nonneg ht.1.le 3)]
      have hθ := (thetaParam_bounds ht.1 (by linarith [ht.2])).2
      unfold thetaUpper at hθ
      linarith only [hθ, hfrac])
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hlow := hmonoLow hzero ⟨hb0, hb1⟩ hb0
  have hupp := hmonoUp hzero ⟨hb0, hb1⟩ hb0
  simp [lower, hD0] at hlow
  simp [upper, hD0] at hupp
  constructor <;> linarith

/-- The entropy-defined balance parameter differs from its leading scale by a
uniform cubic error for small positive rates. -/
theorem balanceDeficit_cubic_scale {x b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hdeficit : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4)) :
    |b - Real.sqrt (2 * Real.log 2) * x| ≤
      ((2 * Real.log 2 + (32 / 9 : ℝ) * Real.log 2 ^ 2) / Real.sqrt (2 * Real.log 2)) * x ^ 3 := by
  let l := Real.log 2
  let a := Real.sqrt (2 * l)
  let C := 2 * l + (32 / 9 : ℝ) * l ^ 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have haSq : a ^ 2 = 2 * l := Real.sq_sqrt (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hquadratic := balanceDeficit_quadratic hb0 hb1
  change balanceDeficit b = l * (x ^ 2 + x ^ 4) at hdeficit
  rw [hdeficit] at hquadratic
  have hxx : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hxx (sq_nonneg x)]
  have hbSq : b ^ 2 ≤ 4 * l * x ^ 2 := by
    nlinarith only [hquadratic.1, mul_le_mul_of_nonneg_left hx4 hl.le]
  have hb4 : b ^ 4 ≤ 16 * l ^ 2 * x ^ 4 := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg b) hbSq 2]
  have hSquare : |b ^ 2 - 2 * l * x ^ 2| ≤ C * x ^ 4 := by
    rw [abs_le]
    have hr := mul_nonneg hl.le (pow_nonneg hx0.le 4)
    have hrr := mul_nonneg (sq_nonneg l) (pow_nonneg hx0.le 4)
    dsimp [C]
    constructor <;> nlinarith only [hquadratic.1, hquadratic.2, hb4, hr, hrr]
  have hfactor : |b - a * x| * (b + a * x) = |b ^ 2 - 2 * l * x ^ 2| := by
    rw [← abs_of_nonneg (show 0 ≤ b + a * x by positivity), ← abs_mul]
    congr 1
    calc
      (b - a * x) * (b + a * x) = b ^ 2 - a ^ 2 * x ^ 2 := by ring
      _ = _ := by rw [haSq]
  have hax : 0 < a * x := mul_pos ha hx0
  have hcancel : |b - a * x| * (a * x) ≤ C * x ^ 4 := by
    calc
      _ ≤ |b - a * x| * (b + a * x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb0) (abs_nonneg _)
      _ = |b ^ 2 - 2 * l * x ^ 2| := hfactor
      _ ≤ _ := hSquare
  have hbound : |b - a * x| ≤ C * x ^ 4 / (a * x) := (le_div_iff₀ hax).mpr hcancel
  have hform : C * x ^ 4 / (a * x) = (C / a) * x ^ 3 := by
    field_simp [ha.ne', hx0.ne']
    <;> ring
  simpa only [hform] using hbound

/-- A fourth-order rounding of the entropy tilt preserves the quadratic
accuracy of the linear approximation of `log (1 + s)`. -/
theorem log_tilt_quadratic_error {x s b a C : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hs0 : 0 ≤ s) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hb : |b - a * x| ≤ C * x ^ 3) (hsb : |s - b| ≤ x ^ 4) :
    |Real.log (1 + s) - a * x| ≤ ((a + C + 1) ^ 2 + C + 1) * x ^ 2 := by
  have hx4 : x ^ 4 ≤ x ^ 3 := by
    simpa only [pow_succ _ 3] using mul_le_of_le_one_right (pow_nonneg hx0.le 3) hx1
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    simpa only [pow_succ _ 2] using mul_le_of_le_one_right (pow_nonneg hx0.le 2) hx1
  have hx2 : x ^ 2 ≤ x := by
    simpa only [pow_two] using mul_le_of_le_one_right hx0.le hx1
  have hsApprox : |s - a * x| ≤ (C + 1) * x ^ 3 := by
    calc
      |s - a * x| = |(s - b) + (b - a * x)| := by congr 1 <;> ring
      _ ≤ |s - b| + |b - a * x| := abs_add_le _ _
      _ ≤ _ := by nlinarith only [add_le_add hsb hb, hx4]
  have hlinear : s ≤ (a + C + 1) * x := by
    have hrel := mul_le_mul_of_nonneg_left (hx3.trans hx2) (show 0 ≤ C + 1 by positivity)
    nlinarith only [(abs_le.mp hsApprox).2, hrel]
  have hsSq := pow_le_pow_left₀ hs0 hlinear 2
  rw [mul_pow] at hsSq
  have hsplus : 0 < 1 + s := by positivity
  have hlogUp : Real.log (1 + s) ≤ s := by
    linarith only [Real.log_le_sub_one_of_pos hsplus]
  have hlogLo : s - s ^ 2 ≤ Real.log (1 + s) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsplus)
    rw [Real.log_inv] at h
    have hidentity : 1 - (1 + s)⁻¹ = s / (1 + s) := by
      field_simp [hsplus.ne']
      <;> ring
    have hr : s - s ^ 2 ≤ 1 - (1 + s)⁻¹ := by
      rw [hidentity]
      apply (le_div_iff₀ hsplus).mpr
      nlinarith only [pow_nonneg hs0 3]
    linarith only [h, hr]
  have hlogApprox : |Real.log (1 + s) - s| ≤ s ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlogUp)]
    linarith only [hlogLo]
  calc
    _ = |Real.log (1 + s) - s + (s - a * x)| := by congr 1 <;> ring
    _ ≤ |Real.log (1 + s) - s| + |s - a * x| := abs_add_le _ _
    _ ≤ _ := by
      have hscale := mul_le_mul_of_nonneg_left hx3 (show 0 ≤ C + 1 by positivity)
      nlinarith only [hlogApprox, hsApprox, hsSq, hscale]

/-- The entropy equation defining the small-rate balance parameter has a
solution in the interval on which the quartic error bound applies. -/
theorem exists_balanceDeficit_parameter {x : ℝ} (hx : 0 < x)
    (hsmall : Real.log 2 * (x ^ 2 + x ^ 4) < 1 / 8) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) := by
  let target := Real.log 2 * (x ^ 2 + x ^ 4)
  have ht : 0 < target := by
    dsimp [target]
    exact mul_pos (Real.log_pos (by norm_num)) (by positivity)
  have hzero : balanceDeficit 0 = 0 := by simp [balanceDeficit, one_div]
  have hhalf : (1 / 8 : ℝ) ≤ balanceDeficit (1 / 2) := by
    have h := (balanceDeficit_quadratic (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl).1
    norm_num at h ⊢
    exact h
  have hc : Continuous balanceDeficit := by
    unfold balanceDeficit
    fun_prop
  have htarget : target ∈ Set.Icc (balanceDeficit 0) (balanceDeficit (1 / 2)) :=
    ⟨by rw [hzero]; exact ht.le, hsmall.le.trans hhalf⟩
  obtain ⟨b, hb, hEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc.continuousOn htarget
  have hb0 : 0 < b := by
    by_contra! h
    rw [le_antisymm h hb.1, hzero] at hEq
    linarith only [hEq, ht]
  have hb1 : b < 1 / 2 := by
    by_contra! h
    rw [le_antisymm hb.2 h] at hEq
    change target < 1 / 8 at hsmall
    linarith only [hEq, hhalf, hsmall]
  exact ⟨b, hb0, hb1, hEq⟩

/-- A rational tilt in the required interval exists at every positive rate parameter. -/
theorem exists_rational_rounded_tilt {x b : ℝ} (hx : 0 < x) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ s : ℚ, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 := by
  obtain ⟨s, hlo, hhi⟩ := exists_rat_btwn (max_lt hb0 (sub_lt_self b (pow_pos hx 4)))
  have hs0 := (le_max_left 0 (b - x ^ 4)).trans_lt hlo
  have hsδ := (le_max_right 0 (b - x ^ 4)).trans_lt hlo
  exact ⟨s, hs0, hhi.trans hb1, hhi.le, by linarith only [hsδ]⟩

/-- The natural-log entropy deficit is the Gilbert–Varshamov rate in bits
multiplied by `log 2`. -/
theorem balanceDeficit_eq_log_mul_RGV {b : ℝ} (hblo : -1 < b) (hbhi : b < 1) :
    balanceDeficit b = Real.log 2 * RGV ((1 - b) / 2) := by
  let δ := (1 - b) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change Real.log 2 - Real.binEntropy δ = Real.log 2 * RGV δ
  unfold Real.binEntropy RGV binEnt log2
  rw [if_neg (not_or.mpr ⟨not_le.mpr hδ0, not_le.mpr hδ1⟩), Real.log_inv, Real.log_inv]
  field_simp [hln.ne']
  <;> ring

/-- The entropy-defined balance parameter satisfies the exact rate-and-gap
identity used in the exponential estimate. -/
theorem lowRate_RGV_of_balanceDeficit {x b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4)) :
    RGV ((1 - b) / 2) = x ^ 2 + x ^ 4 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [balanceDeficit_eq_log_mul_RGV (by linarith only [hb0]) (by linarith only [hb1])] at hDeficit
  exact (mul_right_inj' hln.ne').mp hDeficit

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``balanceDeficit, ``hasDerivAt_balanceDeficit, ``balanceDeficit_quadratic,
      ``balanceDeficit_cubic_scale, ``log_tilt_quadratic_error, ``exists_balanceDeficit_parameter,
      ``exists_rational_rounded_tilt, ``balanceDeficit_eq_log_mul_RGV,
      ``lowRate_RGV_of_balanceDeficit] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
