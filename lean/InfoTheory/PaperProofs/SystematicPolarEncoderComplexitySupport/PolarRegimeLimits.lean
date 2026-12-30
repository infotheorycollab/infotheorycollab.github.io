import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpAsymptotics
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarRegimeEstimates

/-! Applying the sharp gate law on the natural scale of each error regime. -/

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Each proposed normalization transfers the two log limits to the gate
    count with exactly the same capacity weights. -/
theorem mixtureSharp_pruned_limit_of_scales (μ : ProbabilityMeasure OverlapLabel) (f g : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {β a b : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (ha : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) / g m) atTop (𝓝 a))
    (hb : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + f m) / g m) atTop (𝓝 b)) :
    Tendsto (fun m : ℕ => ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ) /
      ((2 : ℝ) ^ m * g m)) atTop (𝓝 (2 * (1 - mixtureCapacity μ) * a + 2 * mixtureCapacity μ * b)) := by
  obtain ⟨r,hr,hG⟩ := mixtureSharp_pruned_gate_law μ f hI hβ hf
  have hrem : Tendsto (fun m : ℕ => r m / g m) atTop (𝓝 0) := by
    have h := hr.tendsto_div_nhds_zero.mul hb
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hf,eventually_ge_atTop (2 : ℕ)] with m hfm hm
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hPos : 0 < Real.logb 2 ((m : ℝ) + f m) :=
      Real.logb_pos (by norm_num) (by linarith only [hmR,hfm.1])
    by_cases hz : g m = 0
    · simp [hz]
    · field_simp [hPos.ne',hz]
  let I := mixtureCapacity μ
  have h := ((ha.const_mul (2 * (1 - I))).add (hb.const_mul (2 * I))).add hrem
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [] with m
  rw [hG]
  rw [mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ m ≠ 0), add_div, add_div]
  simp only [← mul_div_assoc, I]

/-- An asymptotically negligible nonnegative addend changes the threshold
    logarithm by a term tending to zero. -/
theorem polarLogb_add_small (f e : ℕ → ℝ)
    (hf : ∀ᶠ m : ℕ in atTop, 0 < f m) (he : ∀ᶠ m : ℕ in atTop, 0 ≤ e m)
    (hRatio : Tendsto (fun m : ℕ => e m / f m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => Real.logb 2 (f m + e m) - Real.logb 2 (f m)) atTop (𝓝 0) := by
  have hOne : Tendsto (fun m : ℕ => 1 + e m / f m) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hRatio
  have h := (Real.continuousAt_logb (b := 2) (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hOne
  rw [Real.logb_one] at h
  apply h.congr'
  filter_upwards [hf,he] with m hfm hem
  have hRatioNe : 1 + e m / f m ≠ 0 := ne_of_gt (by positivity)
  have hProduct : f m + e m = f m * (1 + e m / f m) := by field_simp [hfm.ne']
  rw [hProduct, Real.logb_mul hfm.ne' hRatioNe, add_sub_cancel_left]
  rfl

/-- Shifting the threshold exponent by the block depth preserves the
    leading logarithmic cost whenever the target exponent dominates m. -/
theorem polarLogb_shift_for_error_target (g : ℕ → ℝ)
    (hg : ∀ᶠ m : ℕ in atTop, 0 < g m) (hRatio : Tendsto (fun m : ℕ => (m : ℝ) / g m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => Real.logb 2 (m + ((m : ℝ) + g m)) - Real.logb 2 (m + g m)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun m : ℕ => (2 * (m : ℝ)) / g m) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hRatio.const_mul (2 : ℝ)
  have h1Log := polarLogb_add_small g (fun m : ℕ => m) hg (Eventually.of_forall fun _ => by positivity) hRatio
  have h2Log := polarLogb_add_small g (fun m : ℕ => 2 * (m : ℝ)) hg (Eventually.of_forall fun _ => by positivity) h2
  have h := h2Log.sub h1Log
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [] with m
  rw [show (m : ℝ) + ((m : ℝ) + g m) = g m + 2 * m by ring, add_comm (m : ℝ) (g m)]
  ring

/-- Any strictly larger admissible linear exponent accommodates the
    additive block depth when the original exponent dominates that depth. -/
theorem polar_shifted_threshold_admissible (f : ℕ → ℝ) {β β' : ℝ} (hβ : β < β')
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) + f m ∧ (m : ℝ) + f m ≤ (2 : ℝ) ^ (β' * (m : ℝ)) := by
  have hGap : 0 < β' - β := sub_pos.mpr hβ
  filter_upwards [hf,(tendsto_order.1 hRatio).2 1 zero_lt_one,
    eventually_ge_atTop ⌈1 / (β' - β)⌉₊] with m hfm hSmall hm
  have hM : (m : ℝ) ≤ f m := by
    have h := (div_lt_iff₀ (zero_lt_one.trans_le hfm.1)).mp hSmall
    simpa only [one_mul] using h.le
  have hmR : 1 / (β' - β) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hExp : 1 + β * (m : ℝ) ≤ β' * (m : ℝ) := by
    nlinarith only [(div_le_iff₀ hGap).mp hmR]
  refine ⟨by linarith only [hfm.1,Nat.cast_nonneg (α := ℝ) m],?_⟩
  calc
    _ ≤ 2 * f m := by linarith only [hM]
    _ ≤ 2 * (2 : ℝ) ^ (β * (m : ℝ)) := mul_le_mul_of_nonneg_left hfm.2 (by norm_num)
    _ = (2 : ℝ) ^ (1 + β * (m : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp

/-- Adding the block depth to a superlinear target exponent gives the
    requested block-error target without changing the leading gate limit. -/
theorem mixtureSharp_shifted_pruned_limit (μ : ProbabilityMeasure OverlapLabel) (f g : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo 0 1) {β β' a b : ℝ}
    (hβ' : β' ∈ Set.Ioo 0 (1 / 2 : ℝ)) (hβ : β < β')
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (hg : Tendsto g atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0))
    (ha : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) / g m) atTop (𝓝 a))
    (hb : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + f m) / g m) atTop (𝓝 b)) :
    Tendsto (fun m : ℕ => ((PrunedCircuit.compile m
      (mixtureThresholdInformation μ ((m : ℝ) + f m))).gates : ℝ) /
      ((2 : ℝ) ^ m * g m)) atTop (𝓝 (2 * (1 - mixtureCapacity μ) * a + 2 * mixtureCapacity μ * b)) := by
  have hPos : ∀ᶠ m : ℕ in atTop, 0 < f m := hf.mono fun _ hh => zero_lt_one.trans_le hh.1
  have hShift := polarLogb_shift_for_error_target f hPos hRatio
  have hInv : Tendsto (fun m : ℕ => (g m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have hh := hShift.mul hInv
  rw [zero_mul] at hh
  have hErr : Tendsto (fun m : ℕ => (Real.logb 2 ((m : ℝ) + ((m : ℝ) + f m)) -
      Real.logb 2 ((m : ℝ) + f m)) / g m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv] using hh
  have hFull : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + ((m : ℝ) + f m)) / g m) atTop (𝓝 b) := by
    have h := hb.add hErr
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [] with m
    rw [← add_div]
    congr 1
    ring
  exact mixtureSharp_pruned_limit_of_scales μ (fun m : ℕ => (m : ℝ) + f m) g hI hβ'
    (polar_shifted_threshold_admissible f hβ hf hRatio) ha hFull

private theorem mixtureSharp_pruned_limit_large_threshold (μ : ProbabilityMeasure OverlapLabel)
    (f g : ℕ → ℝ) (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1)
    {β a b : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (hg : Tendsto g atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0))
    (ha : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) / g m) atTop (𝓝 a))
    (hb : Tendsto (fun m : ℕ => Real.logb 2 (f m) / g m) atTop (𝓝 b)) (addDepth : Bool) :
    Tendsto (fun m : ℕ => ((PrunedCircuit.compile m
      (mixtureThresholdInformation μ (if addDepth then (m : ℝ) + f m else f m))).gates : ℝ) /
      ((2 : ℝ) ^ m * g m)) atTop (𝓝 (2 * (1 - mixtureCapacity μ) * a + 2 * mixtureCapacity μ * b)) := by
  have hfPos : ∀ᶠ m : ℕ in atTop, 0 < f m := hf.mono fun _ h => zero_lt_one.trans_le h.1
  have hShift := polarLogb_add_small f (fun m : ℕ => (m : ℝ)) hfPos (Eventually.of_forall fun _ => by positivity) hRatio
  have hInv : Tendsto (fun m : ℕ => (g m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have h := hShift.mul hInv
  rw [zero_mul] at h
  have hErr : Tendsto (fun m : ℕ => (Real.logb 2 ((m : ℝ) + f m) - Real.logb 2 (f m)) / g m)
      atTop (𝓝 0) := by
    simpa only [add_comm, div_eq_mul_inv] using h
  have hFull : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + f m) / g m) atTop (𝓝 b) := by
    have hh := hb.add hErr
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [] with m
    rw [← add_div]
    congr 1
    ring
  cases addDepth
  · exact mixtureSharp_pruned_limit_of_scales μ f g hI hβ hf ha hFull
  · let β' := (β + 1 / 2) / 2
    have hLt : β < β' := by dsimp [β']; linarith only [hβ.2]
    have hAdmissible : β' ∈ Set.Ioo 0 (1 / 2 : ℝ) :=
      ⟨hβ.1.trans hLt, by dsimp [β']; linarith only [hβ.2]⟩
    exact mixtureSharp_shifted_pruned_limit μ f g hI hAdmissible hLt hf hg hRatio ha hFull

private theorem logb_nat_div_self_tendsto :
    Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
  (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem threshold_admissible_of_log_small (f : ℕ → ℝ) {β : ℝ} (hβ : 0 < β)
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m)
    (h : Tendsto (fun m : ℕ => Real.logb 2 (f m) / (m : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)) := by
  filter_upwards [hf,(tendsto_order.1 h).2 β hβ,eventually_gt_atTop (0 : ℕ)] with m hfm hs hm
  refine ⟨hfm, ?_⟩
  have hPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans_le hfm)).mp
    ((div_lt_iff₀ hPos).mp hs).le

/-- The quasi-polynomial error regime has the printed coefficient at
    the double logarithm of the block length for both threshold exponents. -/
theorem mixtureSharp_quasipolynomial_error_limit (μ : ProbabilityMeasure OverlapLabel)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {d : ℝ} (hd : 1 < d) (addDepth : Bool) :
    let f (m : ℕ) := (m : ℝ) ^ d
    let exponent (m : ℕ) := if addDepth then (m : ℝ) + f m else f m
    Tendsto (fun m : ℕ =>
      ((PrunedCircuit.compile m (mixtureThresholdInformation μ (exponent m))).gates : ℝ) /
        ((2 : ℝ) ^ m * Real.logb 2 (m : ℝ)))
      atTop (𝓝 (2 * (1 + (d - 1) * mixtureCapacity μ))) := by
  let f (m : ℕ) := (m : ℝ) ^ d
  let g (m : ℕ) := Real.logb 2 (m : ℝ)
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have hg : Tendsto g atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hF : ∀ᶠ m : ℕ in atTop, 1 ≤ f m := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact Real.one_le_rpow (by exact_mod_cast hm) hd₀.le
  have hLogF (m : ℕ) (hm : 0 < m) : Real.logb 2 (f m) = d * g m :=
    Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr hm)
  have hSlow : Tendsto (fun m : ℕ => Real.logb 2 (f m) / (m : ℝ)) atTop (𝓝 0) := by
    have h := logb_nat_div_self_tendsto.const_mul d
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    rw [hLogF m hm, mul_div_assoc]
  have hAdmit := threshold_admissible_of_log_small f (by norm_num : (0 : ℝ) < 1/4) hF hSlow
  have ha : Tendsto (fun m : ℕ => g m / g m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hg.eventually_gt_atTop 0] with m hm
    exact (div_self hm.ne').symm
  have hb : Tendsto (fun m : ℕ => Real.logb 2 (f m) / g m) atTop (𝓝 d) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ),hg.eventually_gt_atTop 0] with m hm hm'
    rw [hLogF m hm, mul_div_cancel_right₀ _ hm'.ne']
  have hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (m : ℝ) ^ (-(d-1)) = _
    rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hm), Real.rpow_one]
  have h := mixtureSharp_pruned_limit_large_threshold μ f g hI
    (show (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ) by constructor <;> norm_num) hAdmit hg hRatio ha hb addDepth
  rw [show 2 * (1 - mixtureCapacity μ) * 1 + 2 * mixtureCapacity μ * d =
    2 * (1 + (d - 1) * mixtureCapacity μ) by ring] at h
  exact h

/-- The sub-exponential error regime has coefficient twice the capacity
    in units of N m^α for both threshold exponents. -/
theorem mixtureSharp_subexponential_error_limit (μ : ProbabilityMeasure OverlapLabel)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (addDepth : Bool) :
    let f (m : ℕ) := (2 : ℝ) ^ ((m : ℝ) ^ α)
    let exponent (m : ℕ) := if addDepth then (m : ℝ) + f m else f m
    Tendsto (fun m : ℕ =>
      ((PrunedCircuit.compile m (mixtureThresholdInformation μ (exponent m))).gates : ℝ) /
        ((2 : ℝ) ^ m * (m : ℝ) ^ α))
      atTop (𝓝 (2 * mixtureCapacity μ)) := by
  let g (m : ℕ) := (m : ℝ) ^ α
  let f (m : ℕ) := (2 : ℝ) ^ g m
  have hLogF (m : ℕ) : Real.logb 2 (f m) = g m :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg : Tendsto g atTop atTop := (tendsto_rpow_atTop hα.1).comp hNat
  have hF : ∀ᶠ m : ℕ in atTop, 1 ≤ f m :=
    Eventually.of_forall fun _ => Real.one_le_rpow (by norm_num) (by dsimp [g]; positivity)
  have hSlow : Tendsto (fun m : ℕ => Real.logb 2 (f m) / (m : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)).comp hNat
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (m : ℝ) ^ (-(1 - α)) = _
    rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hm), Real.rpow_one, hLogF]
  have hAdmit := threshold_admissible_of_log_small f (by norm_num : (0 : ℝ) < 1/4) hF hSlow
  have ha : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) / g m) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => Real.log (m : ℝ) / g m) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hα.1).tendsto_div_nhds_zero.comp hNat
    have hh := h.const_mul (Real.log 2)⁻¹
    simpa only [Function.comp_apply, Real.logb, g, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm, mul_zero, zero_mul] using hh
  have hb : Tendsto (fun m : ℕ => Real.logb 2 (f m) / g m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hg.eventually_gt_atTop 0] with m hm
    rw [hLogF, div_self hm.ne']
  have hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) (Real.log 2)
      (Real.log_pos (by norm_num))).comp hg
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (g m) ^ (1 / α) * Real.exp (-Real.log 2 * g m) = (m : ℝ) / f m
    have he : (g m) ^ (1 / α) = m := by
      change ((m : ℝ) ^ α) ^ (1 / α) = _
      rw [← Real.rpow_mul (Nat.cast_nonneg m),
        show α * (1 / α) = 1 by field_simp [hα.1.ne'], Real.rpow_one]
    rw [he]
    change (m : ℝ) * Real.exp (-Real.log 2 * g m) = (m : ℝ) / (2 : ℝ) ^ g m
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have h := mixtureSharp_pruned_limit_large_threshold μ f g hI
    (show (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ) by constructor <;> norm_num) hAdmit hg hRatio ha hb addDepth
  simpa only [f,g,mul_zero,mul_one,zero_add] using h

/-- On the same threshold code, the gate count crosses the square-root
    block-depth scale exactly at α = 1/2. -/
theorem mixtureSharp_subexponential_crossing (μ : ProbabilityMeasure OverlapLabel)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let gates (m : ℕ) :=
      ((PrunedCircuit.compile m (mixtureThresholdInformation μ ((2 : ℝ) ^ ((m : ℝ) ^ α)))).gates : ℝ)
    let reference (m : ℕ) := (2 : ℝ) ^ m * (m : ℝ) ^ (1 / 2 : ℝ)
    (α < 1 / 2 → gates =o[atTop] reference) ∧
      (α = 1 / 2 → gates =Θ[atTop] reference) ∧
      (1 / 2 < α → reference =o[atTop] gates) := by
  let gates (m : ℕ) :=
    ((PrunedCircuit.compile m (mixtureThresholdInformation μ ((2 : ℝ) ^ ((m : ℝ) ^ α)))).gates : ℝ)
  let scale (a : ℝ) (m : ℕ) := (2 : ℝ) ^ m * (m : ℝ) ^ a
  have hLimit : Tendsto (fun m : ℕ => gates m / scale α m) atTop (𝓝 (2 * mixtureCapacity μ)) :=
    mixtureSharp_subexponential_error_limit μ hI hα false
  have hΘ : gates =Θ[atTop] scale α :=
    (isTheta_of_div_tendsto_nhds_ne_zero (f := scale α) (g := gates) hLimit
      (mul_ne_zero (by norm_num) hI.1.ne')).symm
  have hScale (a b : ℝ) (hab : a < b) : scale a =o[atTop] scale b := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hNonzero : scale b m ≠ 0 :=
        mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) b).ne'
      exact fun h => (hNonzero h).elim
    · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      change (m : ℝ) ^ (-(b - a)) = ((2 : ℝ) ^ m * (m : ℝ) ^ a) / ((2 : ℝ) ^ m * (m : ℝ) ^ b)
      rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hm), mul_div_mul_left _ _ (by positivity)]
  change (α < 1 / 2 → gates =o[atTop] scale (1 / 2)) ∧
    (α = 1 / 2 → gates =Θ[atTop] scale (1 / 2)) ∧
    (1 / 2 < α → scale (1 / 2) =o[atTop] gates)
  exact ⟨fun h => hΘ.trans_isLittleO (hScale _ _ h),
    fun h => by simpa only [h] using hΘ, fun h => (hScale _ _ h).trans_isTheta hΘ.symm⟩

/-- The stretched-exponential regime has the printed coefficient
    (2β I(W)) when the gate count is normalized by (Nm). -/
theorem mixtureSharp_stretched_error_limit (μ : ProbabilityMeasure OverlapLabel)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ)) (addDepth : Bool) :
    let f (m : ℕ) := (2 : ℝ) ^ (β * (m : ℝ))
    let exponent (m : ℕ) := if addDepth then (m : ℝ) + f m else f m
    Tendsto (fun m : ℕ =>
      ((PrunedCircuit.compile m (mixtureThresholdInformation μ (exponent m))).gates : ℝ) /
        ((2 : ℝ) ^ m * m))
      atTop (𝓝 (2 * β * mixtureCapacity μ)) := by
  let f (m : ℕ) := (2 : ℝ) ^ (β * (m : ℝ))
  have hAdmit : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)) :=
    Eventually.of_forall fun m : ℕ =>
      ⟨Real.one_le_rpow (by norm_num) (mul_nonneg hβ.1.le (Nat.cast_nonneg m)), le_rfl⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hRatio : Tendsto (fun m : ℕ => (m : ℝ) / f m) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (β * Real.log 2)
      (mul_pos hβ.1 (Real.log_pos (by norm_num)))).comp hNat
    apply h.congr'
    filter_upwards [] with m
    change (m : ℝ) ^ (1 : ℝ) * Real.exp (-(β * Real.log 2) * m) =
      (m : ℝ) / (2 : ℝ) ^ (β * (m : ℝ))
    rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hb : Tendsto (fun m : ℕ => Real.logb 2 (f m) / (m : ℝ)) atTop (𝓝 β) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change β = Real.logb 2 ((2 : ℝ) ^ (β * (m : ℝ))) / (m : ℝ)
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  have h := mixtureSharp_pruned_limit_large_threshold μ f (fun m : ℕ => (m : ℝ)) hI hβ hAdmit hNat
    hRatio logb_nat_div_self_tendsto hb addDepth
  rw [show 2 * (1 - mixtureCapacity μ) * 0 + 2 * mixtureCapacity μ * β =
    2 * β * mixtureCapacity μ by ring] at h
  exact h

/-- The linear threshold exponent used for a polynomial block-error target
    gives the printed bound for both decoders on the same code. -/
theorem polarThreshold_uniformBlockError_polynomial_le {m : ℕ}
    (μ : ProbabilityMeasure OverlapLabel) (d : ℝ) :
    let c := PrunedCircuit.compile m (mixtureThresholdInformation μ ((1 + d) * (m : ℝ)))
    uniformBmsBlockError μ c c ≤ ((2 : ℝ) ^ m) ^ (-d) ∧
      uniformBmsBlockError μ c (becExpandedSC c) ≤ ((2 : ℝ) ^ m) ^ (-d) := by
  have hThreshold : (m : ℝ) + d * (m : ℝ) = (1 + d) * (m : ℝ) := by ring
  have hTarget : Real.exp (-(d * (m : ℝ)) * Real.log 2) = ((2 : ℝ) ^ m) ^ (-d) := by
    rw [Real.rpow_def_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) m), Real.log_pow]
    congr 1
    ring
  simpa only [hThreshold, hTarget] using
    polarThreshold_uniformBlockError_shifted_le (m := m) μ (d * (m : ℝ))

/-- For any eventually admissible threshold with f(m)=O(m), the two
    log scales coincide at leading order and the coefficient is exactly two. -/
theorem mixtureSharp_atMost_linear_error_limit (μ : ProbabilityMeasure OverlapLabel) (f : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo 0 1) (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m)
    (hO : f =O[atTop] fun m : ℕ => (m : ℝ)) :
    Tendsto (fun m : ℕ => ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ) /
      ((2 : ℝ) ^ m * Real.logb 2 (m : ℝ))) atTop (𝓝 2) := by
  let g (m : ℕ) := Real.logb 2 (m : ℝ)
  obtain ⟨C,hC⟩ := hO
  let K := max 1 C
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hBound : ∀ᶠ m : ℕ in atTop, f m ≤ K * m := by
    filter_upwards [hC.bound,hf] with m h hfm
    rw [Real.norm_of_nonneg (zero_le_one.trans hfm), Real.norm_of_nonneg (Nat.cast_nonneg m)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg m))
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg : Tendsto g atTop atTop := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp hNat
  have hAdmitSlow : Tendsto (fun m : ℕ => Real.logb 2 (f m) / (m : ℝ)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp hNat
    have hUp := (hInv.const_mul (Real.logb 2 K)).add logb_nat_div_self_tendsto
    rw [mul_zero, add_zero] at hUp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    · filter_upwards [hf] with m hfm
      exact div_nonneg (Real.logb_nonneg (by norm_num) hfm) (Nat.cast_nonneg m)
    · filter_upwards [hf,hBound,eventually_gt_atTop (0 : ℕ)] with m hfm hbm hm
      have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (zero_lt_one.trans_le hfm) hbm
      rw [Real.logb_mul hK.ne' hm₀.ne'] at h
      have hh := div_le_div_of_nonneg_right h hm₀.le
      rw [add_div] at hh
      simpa only [div_eq_mul_inv, one_div, one_mul] using hh
  have hAdmit := threshold_admissible_of_log_small f (by norm_num : (0 : ℝ) < 1 / 4) hf hAdmitSlow
  have ha : Tendsto (fun m : ℕ => g m / g m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hg.eventually_gt_atTop 0] with m hm
    exact (div_self hm.ne').symm
  have hb : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + f m) / g m) atTop (𝓝 1) := by
    have hInv : Tendsto (fun m : ℕ => 1 / g m) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp hg
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hUp := hOne.add (hInv.const_mul (Real.logb 2 (1 + K)))
    rw [mul_zero,add_zero] at hUp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    · filter_upwards [hf,hg.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with m hfm hgm hm
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hm)
        (show (m : ℝ) ≤ m + f m by linarith only [hfm])
      exact (le_div_iff₀ hgm).mpr (by simpa only [one_mul] using h)
    · filter_upwards [hf,hBound,hg.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with m hfm hbm hgm hm
      have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hx : (m : ℝ) + f m ≤ (1 + K) * m := by nlinarith only [hbm]
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith only [hfm, hm₀]) hx
      rw [Real.logb_mul (by positivity : (1 + K : ℝ) ≠ 0) hm₀.ne'] at h
      have he := div_le_div_of_nonneg_right h hgm.le
      change _ ≤ (Real.logb 2 (1 + K) + g m) / g m at he
      rw [add_div, div_self hgm.ne', add_comm (_ / g m) (1 : ℝ),
        ← mul_one_div (Real.logb 2 (1 + K)) (g m)] at he
      exact he
  have h := mixtureSharp_pruned_limit_of_scales μ f g hI
    (show (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ) by constructor <;> norm_num) hAdmit ha hb
  convert h using 1
  simp only [mul_one]
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
