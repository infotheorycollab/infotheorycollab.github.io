import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.NearZeroEntropy
import Mathlib.Analysis.Asymptotics.Ring

/-! # Exact square-root scale for the expurgated branch at zero rate -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Asymptotics Filter Set
open scoped Topology

private theorem log_one_add_taylor_two :
    (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2) =O[𝓝 0] (fun x : ℝ => x ^ 3) := by
  apply IsBigO.of_bound 2
  filter_upwards [Ioo_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hAbs : |x| < 1 / 2 := abs_lt.mpr hx
  have hBound := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg]; linarith : |(-x)| < 1) 2
  have hDen : 0 < 1 - |x| := by linarith
  have hTwo : (1 - |x|)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hDen).mpr (by linarith)
  have hNorm : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ |x| ^ 3 / (1 - |x|) := by
    convert hBound using 1 <;> simp only [abs_neg, sub_neg_eq_add, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_one]
    congr 1
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hNorm.trans (by
    rw [div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hTwo (by positivity))

private theorem entropy_half_taylor_two :
    (fun η : ℝ => (1 - h2 (1 / 2 - η)) * Real.log 2 - 2 * η ^ 2)
      =O[𝓝[>] 0] (fun η : ℝ => η ^ 3) := by
  let l : Filter ℝ := 𝓝[>] 0
  let leftWeight (η : ℝ) := 1 / 2 - η
  let rightWeight (η : ℝ) := 1 / 2 + η
  have hSide (a : ℝ) : Tendsto (fun η : ℝ => a * η) l (𝓝 0) := by
    have hId : Tendsto (fun η : ℝ => η) l (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hId.const_mul a
  have hLog (a : ℝ) : (fun η => Real.log (1 + a * η) - a * η + (a * η) ^ 2 / 2)
      =O[l] (fun η : ℝ => η ^ 3) :=
    (log_one_add_taylor_two.comp_tendsto (hSide a)).trans
      (((isBigO_refl (fun η : ℝ => η ^ 3) l).const_mul_left (a ^ 3)).congr_left fun η => by
        change a ^ 3 * η ^ 3 = (a * η) ^ 3
        exact (mul_pow a η 3).symm)
  have hMinus : leftWeight =O[l] (fun _ : ℝ => (1 : ℝ)) := by
    have hCont : ContinuousAt leftWeight 0 := by dsimp [leftWeight]; fun_prop
    exact (hCont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hPlus : rightWeight =O[l] (fun _ : ℝ => (1 : ℝ)) := by
    have hCont : ContinuousAt rightWeight 0 := by dsimp [rightWeight]; fun_prop
    exact (hCont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hSum := ((hMinus.mul (hLog (-2))).add (hPlus.mul (hLog 2))).congr_right
    fun η => one_mul (η ^ 3)
  refine hSum.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with η hη hη₁
  change 0 < η at hη
  change η < 1 / 2 at hη₁
  have hx : 0 < leftWeight η := by dsimp [leftWeight]; linarith
  have hy : 0 < rightWeight η := by dsimp [rightWeight]; linarith
  have hScaled : (1 - h2 (leftWeight η)) * Real.log 2 =
      leftWeight η * Real.log (2 * leftWeight η) + rightWeight η * Real.log (2 * rightWeight η) := by
    have hyEq : 1 - leftWeight η = rightWeight η := by dsimp [leftWeight, rightWeight]; ring
    unfold h2 Real.binEntropy
    rw [hyEq, sub_mul, one_mul, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.log_mul (by norm_num) hx.ne', Real.log_mul (by norm_num) hy.ne',
      Real.log_inv, Real.log_inv]
    dsimp [leftWeight, rightWeight]
    ring
  change _ = (1 - h2 (leftWeight η)) * Real.log 2 - 2 * η ^ 2
  rw [hScaled, show 2 * leftWeight η = 1 + -2 * η by dsimp [leftWeight]; ring,
    show 2 * rightWeight η = 1 + 2 * η by dsimp [rightWeight]; ring]
  dsimp [leftWeight, rightWeight]
  ring

/-- The binary entropy deficit has its exact quadratic coefficient at one half. -/
theorem h2_near_half_quadratic_ratio :
    Tendsto (fun η : ℝ => (1 - h2 (1 / 2 - η)) / η ^ 2) (𝓝[>] 0) (𝓝 (2 / Real.log 2)) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hPos : ∀ᶠ η : ℝ in l, 0 < η := self_mem_nhdsWithin
  have hPower : (fun η : ℝ => η ^ 3) =o[l] (fun η : ℝ => η ^ 2) := by
    apply isLittleO_of_tendsto' (hPos.mono fun η hη h => False.elim ((pow_ne_zero _ hη.ne') h))
    refine (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun η : ℝ => η) l (𝓝 0)).congr' ?_
    filter_upwards [hPos] with η hη
    change η = η ^ 3 / η ^ 2
    field_simp [hη.ne']
  have h := ((entropy_half_taylor_two.trans_isLittleO hPower).tendsto_div_nhds_zero.const_add
    (2 : ℝ)).div_const (Real.log 2)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hPos] with η hη
  field_simp [hη.ne', (Real.log_pos one_lt_two).ne']
  ring

/-- The exponent along the actual inverse-entropy branch has the printed
positive square-root coefficient. The choice of inverse is immaterial. -/
theorem expurgated_near_zero_ratio (z : ℝ) (dGV : ℝ → ℝ)
    (hGV : ∀ R : ℝ, 0 < R → R < 1 → dGV R ∈ Ioo (0 : ℝ) (1 / 2) ∧ 1 - h2 (dGV R) = R) :
    Tendsto (fun R : ℝ => (bParam z / 2 - bParam z * dGV R) / Real.sqrt R)
      (𝓝[>] 0) (𝓝 (bParam z * Real.sqrt (Real.log 2 / 2))) := by
  let l : Filter ℝ := 𝓝[>] 0
  let η (R : ℝ) := 1 / 2 - dGV R
  have hRates : ∀ᶠ R : ℝ in l, 0 < R ∧ R < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with R hR₀ hR₁
    exact ⟨hR₀, hR₁⟩
  have hηPos : ∀ᶠ R : ℝ in l, 0 < η R := hRates.mono fun R hR =>
    sub_pos.mpr (hGV R hR.1 hR.2).1.2
  have hη0 : Tendsto η l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let e : ℝ := min (ε / 2) (1 / 4)
    have he₀ : 0 < e := lt_min (by positivity) (by norm_num)
    have he₁ : e ≤ 1 / 4 := min_le_right _ _
    have hPoint : 1 / 2 - e ∈ Icc (0 : ℝ) (1 / 2) := by constructor <;> linarith
    have hThreshold : 0 < 1 - h2 (1 / 2 - e) := by
      have h := h2_strictMonoOn hPoint
        (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) (sub_lt_self _ he₀)
      rw [h2_half] at h
      exact sub_pos.mpr h
    filter_upwards [hRates, nhdsWithin_le_nhds (Iio_mem_nhds hThreshold)] with R hR hSmall
    obtain ⟨hd, hEq⟩ := hGV R hR.1 hR.2
    have hClose : 1 / 2 - e < dGV R := by
      by_contra! h
      have hEnt := h2_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hd) hPoint h
      change R < 1 - h2 (1 / 2 - e) at hSmall
      linarith only [hEnt, hEq, hSmall]
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hd.2)]
    have heε : e ≤ ε / 2 := min_le_left _ _
    linarith
  have hη : Tendsto η l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hη0, hηPos⟩
  have hRatio : Tendsto (fun R : ℝ => R / (η R) ^ 2) l (𝓝 (2 / Real.log 2)) := by
    refine (h2_near_half_quadratic_ratio.comp hη).congr' ?_
    filter_upwards [hRates] with R hR
    change (1 - h2 (1 / 2 - η R)) / (η R) ^ 2 = _
    rw [show 1 / 2 - η R = dGV R by dsimp [η]; ring, (hGV R hR.1 hR.2).2]
  have hInv : Tendsto (fun R : ℝ => (η R) ^ 2 / R) l (𝓝 (Real.log 2 / 2)) := by
    simpa only [inv_div] using hRatio.inv₀ (div_pos zero_lt_two (Real.log_pos one_lt_two)).ne'
  have hLimit := (Real.continuous_sqrt.continuousAt.tendsto.comp hInv).const_mul (bParam z)
  refine hLimit.congr' ?_
  filter_upwards [hηPos] with R hηR
  change bParam z * Real.sqrt ((η R) ^ 2 / R) = _
  rw [Real.sqrt_div (sq_nonneg (η R)), Real.sqrt_sq hηR.le, ← mul_div_assoc]
  dsimp [η]
  congr 1
  ring

/-- The LP deficit scale is strictly smaller than the expurgated square-root scale. -/
theorem sNearZero_div_sqrt_tendsto_zero :
    Tendsto (fun R : ℝ => sNearZero R / Real.sqrt R) (𝓝[>] 0) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hLog : Tendsto (fun R : ℝ => log2 (1 / R)) l atTop := by
    simpa only [Function.comp_apply, one_div, log2] using
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const (Real.log_pos one_lt_two)
  have hinv := tendsto_inv_atTop_zero.comp hLog
  have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hinv
  rw [Real.sqrt_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hLog.eventually_gt_atTop 0] with R hR hL
  change 0 < R at hR
  change Real.sqrt (log2 (1 / R))⁻¹ = sNearZero R / Real.sqrt R
  unfold sNearZero
  rw [Real.sqrt_inv, Real.sqrt_div hR.le]
  field_simp [(Real.sqrt_pos.mpr hR).ne', (Real.sqrt_pos.mpr hL).ne']

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``h2_near_half_quadratic_ratio, ``expurgated_near_zero_ratio,
      ``sNearZero_div_sqrt_tendsto_zero] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
