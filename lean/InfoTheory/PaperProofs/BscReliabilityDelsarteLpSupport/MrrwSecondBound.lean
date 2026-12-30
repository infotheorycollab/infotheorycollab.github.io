import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs

/-! # The two MRRW bounds and the Burnashev threshold -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

/-- Entropy of the binary spectrum in the MRRW2 and masked cq rate formulas. -/
def mrrwEntropy (x : ℝ) : ℝ := h2 ((1 - Real.sqrt (1 - x)) / 2)

private def mrrw2Objective (δ u : ℝ) : ℝ :=
  1 + mrrwEntropy (u ^ 2) - mrrwEntropy (u ^ 2 + 2 * δ * u + 2 * δ)

/-- The second MRRW rate, in the manuscript's one-dimensional form. -/
def MRRW2 (δ : ℝ) : ℝ :=
  sInf (mrrw2Objective δ '' Icc 0 (1 - 2 * δ))

/-- The rate threshold expressed with the manuscript's BSC tilt. -/
def burnashevThreshold (p : ℝ) : ℝ :=
  let q := qParam (zBSC p)
  min (MRRW1 q) (MRRW2 q)

private theorem mrrw2_isLeast {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    IsLeast (mrrw2Objective δ '' Icc 0 (1 - 2 * δ)) (MRRW2 δ) := by
  have hContinuous : Continuous (mrrw2Objective δ) := by
    unfold mrrw2Objective mrrwEntropy
    have hInner : Continuous (fun x : ℝ => (1 - Real.sqrt (1 - x)) / 2) := by fun_prop
    have hOuter := continuous_h2.comp hInner
    exact (continuous_const.add (hOuter.comp (continuous_id.pow 2))).sub
      (hOuter.comp (by fun_prop))
  obtain ⟨u, hu, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show 0 ≤ 1 - 2 * δ by linarith)) hContinuous.continuousOn
  have hLeast : IsLeast (mrrw2Objective δ '' Icc 0 (1 - 2 * δ)) (mrrw2Objective δ u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (isMinOn_iff.mp hMin) v hv
  simpa only [MRRW2, hLeast.csInf_eq] using hLeast

/-- The endpoint in the second MRRW optimization recovers the first bound. -/
theorem mrrw2_le_mrrw1 {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) :
    MRRW2 δ ≤ MRRW1 δ := by
  have hEndpoint : 1 - 2 * δ ∈ Icc (0 : ℝ) (1 - 2 * δ) := ⟨by linarith [hδ.2], le_rfl⟩
  have hBound := (mrrw2_isLeast hδ.2).2
    (show mrrw2Objective δ (1 - 2 * δ) ∈ mrrw2Objective δ '' Icc 0 (1 - 2 * δ) from
      ⟨1 - 2 * δ, hEndpoint, rfl⟩)
  refine hBound.trans_eq ?_
  have hOne : (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 := by ring
  have hSquare : 1 - (1 - 2 * δ) ^ 2 = 4 * (δ * (1 - δ)) := by ring
  have hFour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hArg : (1 - 2 * Real.sqrt (δ * (1 - δ))) / 2 =
      1 / 2 - Real.sqrt (δ * (1 - δ)) := by ring
  unfold mrrw2Objective mrrwEntropy MRRW1
  rw [hOne, hSquare, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hFour, hArg]
  simp only [sub_self, Real.sqrt_zero, sub_zero, h2_half]
  ring

private theorem mrrwEntropy_strictMonoOn : StrictMonoOn mrrwEntropy (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hPositive (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - Real.sqrt (1 - u)) / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
    have hRoot : Real.sqrt (1 - u) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - u ≤ 1 by linarith [hu.1])
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - u)]⟩
  have hRoot : Real.sqrt (1 - y) < Real.sqrt (1 - x) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hy.2) (sub_lt_sub_left hxy 1)
  exact h2_strictMonoOn (hPositive x hx) (hPositive y hy) (by linarith)

private theorem mrrwEntropy_one : mrrwEntropy 1 = 1 := by
  norm_num [mrrwEntropy, h2_half]

private theorem mrrw2_arg_mem {δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ∈ Icc 0 (1 - 2 * δ)) :
    u ^ 2 + 2 * δ * u + 2 * δ ∈ Icc (0 : ℝ) 1 := by
  have hu₀ := hu.1
  refine ⟨by positivity, ?_⟩
  have h := mul_nonneg (show 0 ≤ 1 + u by linarith) (sub_nonneg.mpr hu.2)
  nlinarith only [h]

private theorem mrrw2_right {δ : ℝ} :
    mrrw2Objective δ (1 - 2 * δ) = mrrwEntropy ((1 - 2 * δ) ^ 2) := by
  unfold mrrw2Objective
  rw [show (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 by ring,
    mrrwEntropy_one]
  ring

/-- The literal second MRRW bound is strictly decreasing up to half distance.
The feasible endpoint supplies the comparison if the old minimizer leaves the interval. -/
theorem mrrw2_strictAnti : StrictAntiOn MRRW2 (Icc (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  obtain ⟨u, hu, hValue⟩ := (mrrw2_isLeast ha.2).1
  let t := 1 - 2 * b
  have ht : t ∈ Icc 0 (1 - 2 * b) := ⟨by dsimp [t]; linarith [hb.2], le_rfl⟩
  have hOne (δ v : ℝ) (hδ : 0 ≤ δ) (hv : v ∈ Icc 0 (1 - 2 * δ)) :
      v ^ 2 ∈ Icc (0 : ℝ) 1 := by
    have hv₁ : v ≤ 1 := hv.2.trans (by linarith)
    exact ⟨sq_nonneg v, pow_le_one₀ hv.1 hv₁⟩
  rw [← hValue]
  by_cases hU : u ≤ t
  · have huB : u ∈ Icc 0 (1 - 2 * b) := ⟨hu.1, hU⟩
    have hObj : MRRW2 b ≤ mrrw2Objective b u :=
      (mrrw2_isLeast hb.2).2 ⟨u, huB, rfl⟩
    have hArg : u ^ 2 + 2 * a * u + 2 * a < u ^ 2 + 2 * b * u + 2 * b := by
      nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < 1 + u by linarith [hu.1])]
    have hEntropy := mrrwEntropy_strictMonoOn (mrrw2_arg_mem ha.1 hu)
      (mrrw2_arg_mem hb.1 huB) hArg
    exact hObj.trans_lt (by unfold mrrw2Objective; linarith only [hEntropy])
  · have hObj : MRRW2 b ≤ mrrw2Objective b t :=
      (mrrw2_isLeast hb.2).2 ⟨t, ht, rfl⟩
    have hSmall := mrrwEntropy_strictMonoOn (hOne b t hb.1 ht) (hOne a u ha.1 hu)
      (pow_lt_pow_left₀ (lt_of_not_ge hU) ht.1 (by decide : (2 : ℕ) ≠ 0))
    have hLarge := mrrwEntropy_strictMonoOn.monotoneOn (mrrw2_arg_mem ha.1 hu)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (mrrw2_arg_mem ha.1 hu).2
    rw [mrrwEntropy_one] at hLarge
    apply hObj.trans_lt
    change mrrw2Objective b (1 - 2 * b) < mrrw2Objective a u
    rw [mrrw2_right]
    unfold mrrw2Objective
    exact by linarith only [hSmall, hLarge]

/-- Rescaling the feasible interval to the unit interval makes the
optimization continuous even when the original interval collapses. -/
theorem mrrw2_continuousOn : ContinuousOn MRRW2 (Icc (0 : ℝ) (1 / 2)) := by
  let f (x : ℝ × ℝ) := mrrw2Objective x.1 ((1 - 2 * x.1) * x.2)
  have hEntropy : Continuous mrrwEntropy := by
    unfold mrrwEntropy
    exact continuous_h2.comp (by fun_prop)
  have hContinuous : Continuous f := by
    have hScaled : Continuous (fun x : ℝ × ℝ => (1 - 2 * x.1) * x.2) := by fun_prop
    unfold f mrrw2Objective
    exact (continuous_const.add (hEntropy.comp (hScaled.pow 2))).sub
      (hEntropy.comp (by fun_prop))
  have hUniform := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) (1 / 2))).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).uniformContinuousOn_of_continuous
      hContinuous.continuousOn
  have hEvaluate {x t : ℝ} (hx : x ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
      MRRW2 x ≤ f (x, t) := by
    have hWidth : 0 ≤ 1 - 2 * x := by linarith
    exact (mrrw2_isLeast hx).2
      ⟨(1 - 2 * x) * t, ⟨mul_nonneg hWidth ht.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hWidth⟩, rfl⟩
  have hMinimizer {x : ℝ} (hx : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f (x, t) = MRRW2 x := by
    obtain ⟨u, hu, hVal⟩ := (mrrw2_isLeast hx).1
    by_cases hWidth : 1 - 2 * x = 0
    · have hu₀ : u = 0 := le_antisymm (hu.2.trans_eq hWidth) hu.1
      exact ⟨0, by norm_num, by simpa only [f, mul_zero, hu₀] using hVal⟩
    · have hPos : 0 < 1 - 2 * x := lt_of_le_of_ne (by linarith) (Ne.symm hWidth)
      refine ⟨u / (1 - 2 * x), ⟨div_nonneg hu.1 hPos.le, (div_le_one hPos).mpr hu.2⟩, ?_⟩
      simpa only [f, mul_div_cancel₀ _ hWidth] using hVal
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨r, hr, hCompare⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
  refine ⟨r, hr, fun x hx hxy => ?_⟩
  have hPointwise {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      |f (x, t) - f (y, t)| < ε := by
    simpa only [Real.dist_eq] using hCompare (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩
      (by simpa only [dist_prod_same_right] using hxy)
  obtain ⟨u, hu, hAtX⟩ := hMinimizer hx.2
  obtain ⟨v, hv, hAtY⟩ := hMinimizer hy.2
  have hLow := hEvaluate hy.2 hu
  have hHigh := hEvaluate hx.2 hv
  have hU := (abs_lt.mp (hPointwise hu)).1
  have hV := (abs_lt.mp (hPointwise hv)).2
  rw [hAtX] at hU
  rw [hAtY] at hV
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hLow, hU], by linarith only [hHigh, hV]⟩

private theorem mrrw2_zero : MRRW2 0 = 1 := by
  obtain ⟨u, _, hu⟩ := (mrrw2_isLeast (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
  simpa [mrrw2Objective] using hu.symm

private theorem mrrw2_half : MRRW2 (1 / 2) = 0 := by
  obtain ⟨u, hu, hVal⟩ := (mrrw2_isLeast (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)).1
  have hu₀ : u = 0 := le_antisymm (hu.2.trans_eq (by norm_num)) hu.1
  subst u
  have hHalf : h2 (2 : ℝ)⁻¹ = 1 := by simpa only [one_div] using h2_half
  simpa [mrrw2Objective, mrrwEntropy, h2_zero, hHalf] using hVal.symm

/-- The manuscript takes the minimum of the two MRRW rate bounds. -/
def bscLpRate (d : ℝ) : ℝ := min (MRRW1 d) (MRRW2 d)

theorem bscLpRate_strictAnti : StrictAntiOn bscLpRate (Icc (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  simp only [bscLpRate, min_eq_right (mrrw2_le_mrrw1 ha), min_eq_right (mrrw2_le_mrrw1 hb)]
  exact mrrw2_strictAnti ha hb hab

/-- Every interior rate has a unique inverse of the printed minimum of
the two MRRW rate bounds on the half-distance interval. -/
theorem bscLpRate_distance_inverse {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃! d, d ∈ Ioo (0 : ℝ) (1 / 2) ∧ bscLpRate d = R := by
  have hR' : R ∈ Ioo (MRRW2 (1 / 2)) (MRRW2 0) := by
    simpa only [mrrw2_half, mrrw2_zero] using hR
  obtain ⟨d, hd, hValue⟩ := intermediate_value_Ioo'
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) mrrw2_continuousOn hR'
  have hRate : bscLpRate d = R := by
    simpa only [bscLpRate, min_eq_right (mrrw2_le_mrrw1 (Ioo_subset_Icc_self hd))] using hValue
  refine ⟨d, ⟨hd, hRate⟩, fun e he => ?_⟩
  apply bscLpRate_strictAnti.injOn (Ioo_subset_Icc_self he.1) (Ioo_subset_Icc_self hd)
  exact he.2.trans hRate.symm

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``mrrw2_le_mrrw1, ``mrrw2_strictAnti, ``mrrw2_continuousOn,
      ``bscLpRate_strictAnti, ``bscLpRate_distance_inverse] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
