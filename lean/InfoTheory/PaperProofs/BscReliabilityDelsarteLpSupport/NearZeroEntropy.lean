import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Lean.Util.CollectAxioms

/-! # Elementary entropy estimates for the near-zero Delsarte scaling -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

/-- The binary entropy has its exact logarithmic leading term at zero. -/
theorem h2_ratio_log_tendsto :
    Tendsto (fun x : ℝ => h2 x / (x * log2 (1 / x))) (𝓝[>] 0) (𝓝 1) := by
  let u (x : ℝ) := h2 x / (x * log2 (1 / x))
  let L (x : ℝ) := Real.log x⁻¹
  have hLog : Tendsto L (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hMajor : Tendsto (fun x : ℝ => 1 + (L x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hInv : Tendsto (fun x : ℝ => (L x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hLog
    simpa only [add_zero] using hInv.const_add (1 : ℝ)
  have hPoint : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ u x ∧ u x ≤ 1 + (L x)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx₁
    change 0 < x at hx
    change x < 1 at hx₁
    have hOneMinus : 0 < 1 - x := sub_pos.mpr hx₁
    have hL : 0 < L x := Real.log_pos ((one_lt_inv₀ hx).mpr hx₁)
    let E := (1 - x) * Real.log (1 - x)⁻¹
    have hE₀ : 0 ≤ E :=
      mul_nonneg hOneMinus.le (Real.log_nonneg ((one_le_inv₀ hOneMinus).mpr (by linarith)))
    have hE : E ≤ x := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hOneMinus))
        hOneMinus.le
      calc
        E ≤ (1 - x) * ((1 - x)⁻¹ - 1) := h
        _ = x := by field_simp [hOneMinus.ne']; ring
    have hu : u x = 1 + E / (x * L x) := by
      unfold u h2 log2 Real.binEntropy
      rw [one_div]
      change (x * L x + E) / Real.log 2 / (x * (L x / Real.log 2)) = _
      field_simp [hx.ne', hL.ne', (Real.log_pos one_lt_two).ne']
    have hDen : 0 < x * L x := mul_pos hx hL
    rw [hu]
    refine ⟨le_add_of_nonneg_right (div_nonneg hE₀ hDen.le), ?_⟩
    refine add_le_add le_rfl ?_
    calc
      _ ≤ x / (x * L x) := div_le_div_of_nonneg_right hE hDen.le
      _ = _ := by field_simp [hx.ne', hL.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
    (hPoint.mono fun _ h => h.1) (hPoint.mono fun _ h => h.2)

/-- Logarithmic domination of the entropy deficit near one half only requires
a uniform quadratic bound. -/
theorem one_sub_h2_half_sub_le_quadratic {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1 / 2) :
    0 ≤ 1 - h2 (1 / 2 - η) ∧ 1 - h2 (1 / 2 - η) ≤ 4 * η ^ 2 / Real.log 2 := by
  let x : ℝ := 1 / 2 - η
  let y : ℝ := 1 - x
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [x, y]; linarith [hη₀]
  change 0 ≤ 1 - h2 x ∧ 1 - h2 x ≤ 4 * η ^ 2 / Real.log 2
  refine ⟨sub_nonneg.mpr (h2_le_one x), ?_⟩
  apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
  have hScaled : (1 - h2 x) * Real.log 2 =
      x * Real.log (2 * x) + y * Real.log (2 * y) := by
    unfold h2 Real.binEntropy
    change (1 - (x * Real.log x⁻¹ + y * Real.log y⁻¹) / Real.log 2) * Real.log 2 = _
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.log_mul (by norm_num) hx.ne', Real.log_mul (by norm_num) hy.ne',
      Real.log_inv, Real.log_inv]
    dsimp only [y]
    ring
  rw [hScaled]
  calc
    _ ≤ x * (2 * x - 1) + y * (2 * y - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hy.le)
    _ = _ := by dsimp [x, y]; ring

private def mrrwSmallArg (η : ℝ) : ℝ := 1 / 2 - Real.sqrt (1 / 4 - η ^ 2)

private theorem eventually_mrrwSmallArg :
    ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 / 2 ∧ 0 < mrrwSmallArg η ∧ mrrwSmallArg η ≤ 1 / 2 ∧
      mrrwSmallArg η / η ^ 2 = 1 / (1 / 2 + Real.sqrt (1 / 4 - η ^ 2)) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with η hη hHalf
  change 0 < η at hη
  change η < 1 / 2 at hHalf
  let a := Real.sqrt (1 / 4 - η ^ 2)
  have hRad : 0 ≤ 1 / 4 - η ^ 2 := by
    nlinarith only [mul_pos (show 0 < η + 1 / 2 by linarith) (sub_pos.mpr hHalf)]
  have ha : a < 1 / 2 := by
    calc
      _ < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hRad
        (sub_lt_self _ (pow_pos hη _))
      _ = _ := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have haSq : a ^ 2 = 1 / 4 - η ^ 2 := Real.sq_sqrt hRad
  refine ⟨hη, hHalf, sub_pos.mpr ha, sub_le_self _ ha₀, ?_⟩
  change (1 / 2 - a) / η ^ 2 = 1 / (1 / 2 + a)
  apply (div_eq_div_iff (pow_ne_zero _ hη.ne') (by positivity)).mpr
  nlinarith only [haSq]

private theorem log2_inv_square_atTop :
    Tendsto (fun η : ℝ => log2 (1 / η ^ 2)) (𝓝[>] 0) atTop := by
  have hPow : Tendsto (fun η : ℝ => (η⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_apply, inv_pow, one_div, log2] using
    (Real.tendsto_log_atTop.comp hPow).atTop_div_const (Real.log_pos one_lt_two)

/-- The first MRRW bound has the exact squared-distance logarithmic scale. -/
theorem MRRW1_near_half_ratio :
    Tendsto (fun η : ℝ => MRRW1 (1 / 2 - η) / (η ^ 2 * log2 (1 / η ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
  let D (η : ℝ) := 1 / 2 + Real.sqrt (1 / 4 - η ^ 2)
  let a := mrrwSmallArg
  let l : Filter ℝ := 𝓝[>] 0
  let L (η : ℝ) := log2 (1 / η ^ 2)
  have hContA : Continuous a := by unfold a mrrwSmallArg; fun_prop
  have hSqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha₀ : a 0 = 0 := by
    change 1 / 2 - Real.sqrt (1 / 4 - (0 : ℝ) ^ 2) = 0
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, hSqrt, sub_self]
  have ha : Tendsto a l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨ha₀ ▸ hContA.continuousAt.continuousWithinAt,
        eventually_mrrwSmallArg.mono fun _ h => h.2.2.1⟩
  have hContD : Continuous D := by dsimp [D]; fun_prop
  have hD₀ : D 0 = 1 := by
    change 1 / 2 + Real.sqrt (1 / 4 - (0 : ℝ) ^ 2) = 1
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, hSqrt]
    norm_num
  have hD : Tendsto D l (𝓝 1) := hD₀ ▸ hContD.continuousAt.continuousWithinAt
  have haRatio : Tendsto (fun η : ℝ => a η / η ^ 2) l (𝓝 1) := by
    refine (show Tendsto (fun η : ℝ => 1 / D η) l (𝓝 1) from by
      simpa only [one_div, inv_one] using hD.inv₀ one_ne_zero).congr' ?_
    exact eventually_mrrwSmallArg.mono fun _ h => h.2.2.2.2.symm
  have hLogA : Tendsto (fun η : ℝ => log2 (a η / η ^ 2)) l (𝓝 0) := by
    have hContLog : ContinuousAt log2 1 :=
      (Real.continuousAt_log one_ne_zero).div_const _
    have h : Tendsto (fun η : ℝ => log2 (a η / η ^ 2)) l (𝓝 (log2 1)) :=
      hContLog.tendsto.comp haRatio
    rwa [log2_one] at h
  have hInvL : Tendsto (fun η : ℝ => (L η)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log2_inv_square_atTop
  have hRatioLog : Tendsto (fun η : ℝ => log2 (1 / a η) / L η) l (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hLogA.mul hInvL)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_mrrwSmallArg] with η ⟨hη, hη₁, haPos, _, _⟩
    have hηSq : 0 < η ^ 2 := pow_pos hη _
    have hL : 0 < L η := by
      have := log2_lt_log2 zero_lt_one ((one_lt_div hηSq).mpr
        (pow_lt_one₀ hη.le (hη₁.trans (by norm_num)) (by decide : (2 : ℕ) ≠ 0)))
      rwa [log2_one] at this
    change 1 - log2 (a η / η ^ 2) * (L η)⁻¹ = log2 (1 / a η) / L η
    rw [log2_div haPos.ne' hηSq.ne', log2_div (by norm_num) haPos.ne', log2_one]
    have hLη : L η = -log2 (η ^ 2) := by
      dsimp only [L]
      rw [log2_div (by norm_num) hηSq.ne', log2_one, zero_sub]
    field_simp [hL.ne']
    linarith only [hLη]
  have hEntropy := h2_ratio_log_tendsto.comp ha
  have hProd := (hEntropy.mul haRatio).mul hRatioLog
  simp only [mul_one] at hProd
  refine hProd.congr' ?_
  filter_upwards [eventually_mrrwSmallArg] with η ⟨hη, hηHalf, haPos, haHalf, _⟩
  change 0 < a η at haPos
  change a η ≤ 1 / 2 at haHalf
  have haLog : 0 < log2 (1 / a η) := by
    have h := log2_lt_log2 zero_lt_one
      ((one_lt_div haPos).mpr (haHalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)))
    rwa [log2_one] at h
  have hMRRW : MRRW1 (1 / 2 - η) = h2 (a η) := by
    unfold MRRW1 a mrrwSmallArg
    rw [show (1 / 2 - η) * (1 - (1 / 2 - η)) = 1 / 4 - η ^ 2 by ring]
  have hL : 0 < L η := by
    have h := log2_lt_log2 zero_lt_one ((one_lt_div (pow_pos hη 2)).mpr
      (pow_lt_one₀ hη.le (hηHalf.trans (by norm_num)) (by decide : (2 : ℕ) ≠ 0)))
    rwa [log2_one] at h
  change (h2 (a η) / (a η * log2 (1 / a η))) * (a η / η ^ 2) * (log2 (1 / a η) / L η) =
    MRRW1 (1 / 2 - η) / (η ^ 2 * L η)
  rw [hMRRW]
  field_simp [haPos.ne', hη.ne', haLog.ne', hL.ne']

/-- Samorodnitsky's rate has half the first MRRW logarithmic leading term. -/
theorem rSamorodnitsky_near_half_ratio :
    Tendsto (fun η : ℝ => rSamorodnitsky (1 / 2 - η) / (η ^ 2 * log2 (1 / η ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let L (η : ℝ) := log2 (1 / η ^ 2)
  let D (η : ℝ) := (1 - h2 (1 / 2 - η)) / (η ^ 2 * L η)
  have hMajor : Tendsto (fun η : ℝ => (4 / Real.log 2) * (L η)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hInv : Tendsto (fun η : ℝ => (L η)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp log2_inv_square_atTop
    simpa only [mul_zero] using hInv.const_mul (4 / Real.log 2)
  have hPoint : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ D η ∧ D η ≤ (4 / Real.log 2) * (L η)⁻¹ := by
    filter_upwards [eventually_mrrwSmallArg] with η ⟨hη, hHalf, _⟩
    have hL : 0 < L η := by
      have h := log2_lt_log2 zero_lt_one ((one_lt_div (pow_pos hη 2)).mpr
        (pow_lt_one₀ hη.le (hHalf.trans (by norm_num)) (by decide : (2 : ℕ) ≠ 0)))
      rwa [log2_one] at h
    obtain ⟨h₀, h⟩ := one_sub_h2_half_sub_le_quadratic hη.le hHalf
    refine ⟨div_nonneg h₀ (by positivity), ?_⟩
    calc
      D η ≤ (4 * η ^ 2 / Real.log 2) / (η ^ 2 * L η) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp [hη.ne', hL.ne', (Real.log_pos one_lt_two).ne']
  have hDeficit : Tendsto D (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
      (hPoint.mono fun _ h => h.1) (hPoint.mono fun _ h => h.2)
  have h := (hDeficit.add MRRW1_near_half_ratio).div_const (2 : ℝ)
  rw [zero_add] at h
  exact h.congr fun η => by unfold D L rSamorodnitsky; ring

private theorem nearZero_log_atTop :
    Tendsto (fun R : ℝ => log2 (1 / R)) (𝓝[>] 0) atTop := by
  simpa only [Function.comp_apply, one_div, log2] using
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const (Real.log_pos one_lt_two)

private theorem nearZero_eventually_pos :
    ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R ∧ R < 1 ∧ 0 < log2 (1 / R) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with R hR hR₁
  change 0 < R at hR
  change R < 1 at hR₁
  refine ⟨hR, hR₁, ?_⟩
  have h := log2_lt_log2 zero_lt_one ((one_lt_div hR).mpr hR₁)
  rwa [log2_one] at h

private theorem sNearZero_tendsto_zero : Tendsto sNearZero (𝓝[>] 0) (𝓝 0) := by
  have hInv : Tendsto (fun R : ℝ => (log2 (1 / R))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp nearZero_log_atTop
  have hRzero : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hDiv : Tendsto (fun R : ℝ => R / log2 (1 / R)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using hRzero.mul hInv
  have h : Tendsto sNearZero (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hDiv
  rwa [Real.sqrt_zero] at h

/-- Scaling the distance offset by α times the printed near-zero scale
multiplies the logarithmic leading coefficient by α². -/
theorem nearZero_scaled_rate_ratio {f : ℝ → ℝ} {c α : ℝ} (hα : 0 < α)
    (hf : Tendsto (fun η : ℝ => f η / (η ^ 2 * log2 (1 / η ^ 2))) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun R : ℝ => f (α * sNearZero R) / R) (𝓝[>] 0) (𝓝 (α ^ 2 * c)) := by
  let l : Filter ℝ := 𝓝[>] 0
  let L (R : ℝ) := log2 (1 / R)
  let Y (R : ℝ) := α * sNearZero R
  have hLog : Tendsto L l atTop := nearZero_log_atTop
  have hInv : Tendsto (fun R : ℝ => (L R)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hLog
  have hYzero : Tendsto Y l (𝓝 0) := by
    simpa only [Y, mul_zero] using sNearZero_tendsto_zero.const_mul α
  have hYpos : ∀ᶠ R : ℝ in l, 0 < Y R :=
    nearZero_eventually_pos.mono fun R h => mul_pos hα (Real.sqrt_pos.mpr (div_pos h.1 h.2.2))
  have hY : Tendsto Y l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hYzero, hYpos⟩
  have hLogTerm : Tendsto (fun R : ℝ => log2 (L R) / L R) l (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog).div_const (Real.log 2)
    simpa only [Function.comp_apply, id_eq, log2, div_right_comm, zero_div] using h
  have hConstTerm : Tendsto (fun R : ℝ => log2 (α ^ 2) / L R) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (log2 (α ^ 2))
  have hYsq (R : ℝ) (hR : 0 ≤ R) (hL : 0 < L R) : (Y R) ^ 2 = α ^ 2 * R / L R := by
    unfold Y sNearZero
    change (α * Real.sqrt (R / L R)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hR hL.le), mul_div_assoc]
  have hLogRatio : Tendsto (fun R : ℝ => log2 (1 / (Y R) ^ 2) / L R) l (𝓝 1) := by
    have h := (hLogTerm.sub hConstTerm).const_add (1 : ℝ)
    simp only [sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [nearZero_eventually_pos] with R ⟨hR, _, hL⟩
    change 0 < L R at hL
    have hα₂ : (α ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ hα.ne'
    rw [hYsq R hR.le hL, one_div_div, log2_div hL.ne' (mul_ne_zero hα₂ hR.ne'),
      log2_mul hα₂ hR.ne']
    have hBase : log2 R = -L R := by
      unfold L
      rw [log2_div (by norm_num) hR.ne', log2_one, zero_sub, neg_neg]
    rw [hBase]
    change 1 + (log2 (L R) / L R - log2 (α ^ 2) / L R) =
      (log2 (L R) - (log2 (α ^ 2) + -L R)) / L R
    field_simp [hL.ne']
    ring
  have hProd := ((hf.comp hY).mul hLogRatio).const_mul (α ^ 2)
  simp only [mul_one] at hProd
  refine hProd.congr' ?_
  filter_upwards [nearZero_eventually_pos, hYpos, hYzero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with R ⟨hR, _, hL⟩ hY₀ hY₁
  change 0 < L R at hL
  have hYLog : 0 < log2 (1 / (Y R) ^ 2) := by
    have hh := log2_lt_log2 zero_lt_one ((one_lt_div (pow_pos hY₀ 2)).mpr
      (pow_lt_one₀ hY₀.le hY₁ (by decide : (2 : ℕ) ≠ 0)))
    rwa [log2_one] at hh
  change α ^ 2 * (f (Y R) / ((Y R) ^ 2 * log2 (1 / (Y R) ^ 2)) *
    (log2 (1 / (Y R) ^ 2) / L R)) = f (Y R) / R
  rw [hYsq R hR.le hL]
  have hNewLog : log2 (1 / (α ^ 2 * R / L R)) ≠ 0 := by
    rw [← hYsq R hR.le hL]
    exact hYLog.ne'
  generalize log2 (1 / (α ^ 2 * R / L R)) = logTerm at hNewLog ⊢
  field_simp [hR.ne', hL.ne', hα.ne', hNewLog]

theorem MRRW1_eventually_lt_nearZero_rate {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, MRRW1 (1 / 2 - α * sNearZero R) < R ∧ 0 < 1 / 2 - α * sNearZero R := by
  have h := nearZero_scaled_rate_ratio (f := fun η => MRRW1 (1 / 2 - η)) hα MRRW1_near_half_ratio
  have hLimit : α ^ 2 * 1 < 1 := by
    rw [mul_one]
    exact pow_lt_one₀ hα.le hα₁ (by decide : (2 : ℕ) ≠ 0)
  have hY₀ : Tendsto (fun R => α * sNearZero R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using sNearZero_tendsto_zero.const_mul α
  filter_upwards [h.eventually (Iio_mem_nhds hLimit), nearZero_eventually_pos,
    hY₀.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with R hRatio hR hY
  exact ⟨by
    have h₁ := (div_lt_iff₀ hR.1).mp hRatio
    simpa only [one_mul] using h₁, sub_pos.mpr hY⟩

theorem rSamorodnitsky_eventually_gt_nearZero_rate {α : ℝ} (hα : Real.sqrt 2 < α) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, R < rSamorodnitsky (1 / 2 - α * sNearZero R) ∧ 0 < 1 / 2 - α * sNearZero R := by
  have hα₀ : 0 < α := (Real.sqrt_pos.mpr (by norm_num)).trans hα
  have h := nearZero_scaled_rate_ratio (f := fun η => rSamorodnitsky (1 / 2 - η))
    hα₀ rSamorodnitsky_near_half_ratio
  have hLimit : 1 < α ^ 2 * (1 / 2) := by
    have hSq := pow_lt_pow_left₀ hα (Real.sqrt_nonneg 2) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt (by norm_num)] at hSq
    linarith
  have hY₀ : Tendsto (fun R => α * sNearZero R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using sNearZero_tendsto_zero.const_mul α
  filter_upwards [h.eventually (Ioi_mem_nhds hLimit), nearZero_eventually_pos,
    hY₀.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with R hRatio hR hY
  exact ⟨by
    have h₁ := (lt_div_iff₀ hR.1).mp hRatio
    simpa only [one_mul] using h₁, sub_pos.mpr hY⟩

theorem rate_div_sNearZero_tendsto_zero :
    Tendsto (fun R : ℝ => R / sNearZero R) (𝓝[>] 0) (𝓝 0) := by
  have hMulLog : Tendsto (fun R : ℝ => R * log2 (1 / R)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => R * Real.log R) (𝓝[>] 0) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hNeg : Tendsto (fun R : ℝ => -(R * Real.log R) / Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, neg_zero, zero_div] using h.neg.div_const (Real.log 2)
    refine hNeg.congr fun R => ?_
    rw [log2, one_div, Real.log_inv, ← mul_div_assoc, mul_neg]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hMulLog
  simp only [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [nearZero_eventually_pos] with R ⟨hR, _, hL⟩
  have hS₀ : 0 < sNearZero R := Real.sqrt_pos.mpr (div_pos hR hL)
  have hS : (sNearZero R) ^ 2 = R / log2 (1 / R) :=
    Real.sq_sqrt (div_nonneg hR.le hL.le)
  change Real.sqrt (R * log2 (1 / R)) = R / sNearZero R
  rw [← Real.sqrt_sq (div_nonneg hR.le hS₀.le)]
  congr 1
  rw [div_pow, hS]
  field_simp [hR.ne', hL.ne']

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``h2_ratio_log_tendsto, ``one_sub_h2_half_sub_le_quadratic,
      ``MRRW1_near_half_ratio, ``rSamorodnitsky_near_half_ratio, ``nearZero_scaled_rate_ratio,
      ``MRRW1_eventually_lt_nearZero_rate, ``rSamorodnitsky_eventually_gt_nearZero_rate,
      ``rate_div_sNearZero_tendsto_zero] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
