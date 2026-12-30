import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import Lean.Util.CollectAxioms

/-! The leading coefficient of the low-rate multiplier seed length. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem eventually_pos_and_log_pos :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ 0 < log2 (1 / x) := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hx'
  have hlog := Real.log_pos ((one_lt_div (show 0 < x from hx)).mpr hx')
  exact ⟨hx, div_pos hlog (Real.log_pos (by norm_num))⟩

/-- At fixed inner parameters the normalized multiplier seed length is the
tilted order term plus the genus contribution. -/
theorem multiplierSeedRate_eval {k m θ bPlus v γ : ℝ} (hm : m ≠ 0) :
    (k / m) * (θ * (bPlus * m / 2 + v * m / 2) + γ) =
      k * (θ / 2) * (bPlus + v) + (k / m) * γ := by
  field_simp [hm]
  <;> ring

/-- The leading seed coefficient is `p a (a + d)`, where `d = 0` for
the lower tail and `d = 1/c` for the two-sided pole-degree term. -/
theorem lowRate_seedLeadingTerm_tendsto {p a d : ℝ} (hp : 0 < p)
    {θ bPlus v : ℝ → ℝ}
    (hθ : Tendsto (fun x => θ x / (2 * x)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun x => bPlus x / x) (𝓝[>] 0) (𝓝 a))
    (hv : Tendsto (fun x => v x / x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun x => ((lowRateDimension p x : ℝ) * (θ x / 2) * (bPlus x + v x)) /
      (x ^ 2 * log2 (1 / x))) (𝓝[>] 0) (𝓝 (p * a * (a + d))) := by
  have h := ((lowRateDimension_div_log_tendsto hp).mul hθ).mul (hb.add hv)
  refine h.congr' ?_
  filter_upwards [eventually_pos_and_log_pos] with x hx
  field_simp [hx.1.ne', hx.2.ne']
  <;> ring

/-- The genus term vanishes at the seed-rate normalization. -/
theorem lowRate_seedGenusTerm_tendsto {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      ((k : ℝ) / (m : ℝ)) * γ / (x ^ 2 * log2 (1 / x))) (𝓝[>] 0) (𝓝 0) := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => log2 (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hln
    simpa only [Function.comp_def, log2, one_div] using h
  have hinv : Tendsto (fun x : ℝ => (log2 (1 / x))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have h := ((lowRateInnerRate_div_tendsto (zero_lt_two.trans hp) hc).mul
    (lowRate_genusRatio_div_tendsto_zero hp)).mul hinv
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_and_log_pos] with x hx
  field_simp [hx.1.ne', hx.2.ne']
  <;> ring

/-- Combining the tilt and genus contributions gives the complete seed-rate limit
once the normalized tilt and the pole-degree term have their limits. -/
theorem lowRate_multiplierSeedCoefficient_tendsto {p c a d : ℝ} (hp : 2 < p) (hc : 0 < c)
    {θ bPlus v : ℝ → ℝ}
    (hθ : Tendsto (fun x => θ x / (2 * x)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun x => bPlus x / x) (𝓝[>] 0) (𝓝 a))
    (hv : Tendsto (fun x => v x / x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      ((k : ℝ) * (θ x / 2) * (bPlus x + v x) + ((k : ℝ) / (m : ℝ)) * γ) /
        (x ^ 2 * log2 (1 / x))) (𝓝[>] 0) (𝓝 (p * a * (a + d))) := by
  have h := (lowRate_seedLeadingTerm_tendsto (zero_lt_two.trans hp) hθ hb hv).add
    (lowRate_seedGenusTerm_tendsto hp hc)
  simpa only [add_zero, add_div] using h

/-- The upper logarithmic tilt has the same leading slope as twice the
tilt itself when the parameter tends to zero. -/
theorem lowRate_thetaUpper_div_tendsto {s : ℝ → ℝ} {a : ℝ}
    (hs : Tendsto (fun x : ℝ => s x / x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x : ℝ => thetaUpper (s x) / (2 * x)) (𝓝[>] 0) (𝓝 a) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsZero : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have h := hs.mul hx
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_pos_and_log_pos] with x hpos
    exact div_mul_cancel₀ _ hpos.1.ne'
  have hSq : Tendsto (fun x => s x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hsZero.pow 2
  have hDen : Tendsto (fun x => 3 * (1 - s x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 3) := by
    have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, mul_one] using (hOne.sub hSq).const_mul (3 : ℝ)
  have hError := hs.mul (hSq.div hDen (by norm_num : (3 : ℝ) ≠ 0))
  have h := hs.add hError
  simp only [zero_div, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_and_log_pos, (tendsto_order.1 hDen).1 0 (by norm_num)] with x hx hden
  unfold thetaUpper
  simp only [Pi.div_apply]
  have hv : 1 - s x ^ 2 ≠ 0 := by linarith only [hden]
  field_simp [hx.1.ne', hv]

private theorem div_tendsto_of_eventually_cubic_error {f : ℝ → ℝ} {a C : ℝ}
    (herror : ∀ᶠ x : ℝ in 𝓝[>] 0, |f x - a * x| ≤ C * x ^ 3) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 a) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hConst : Tendsto (fun _ : ℝ => a) (𝓝[>] 0) (𝓝 a) := tendsto_const_nhds
  have hC : Tendsto (fun x : ℝ => C * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hx.pow 2).const_mul C
  have hlo : Tendsto (fun x : ℝ => a - C * x ^ 2) (𝓝[>] 0) (𝓝 a) := by
    simpa only [sub_zero] using hConst.sub hC
  have hhi : Tendsto (fun x : ℝ => a + C * x ^ 2) (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using hConst.add hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_pos_and_log_pos, herror] with x hx herr
    apply (le_div_iff₀ hx.1).mpr
    calc
      (a - C * x ^ 2) * x = a * x - C * x ^ 3 := by ring
      _ ≤ f x := by linarith only [(abs_le.mp herr).1]
  · filter_upwards [eventually_pos_and_log_pos, herror] with x hx herr
    apply (div_le_iff₀ hx.1).mpr
    calc
      f x ≤ a * x + C * x ^ 3 := by linarith only [(abs_le.mp herr).2]
      _ = (a + C * x ^ 2) * x := by ring

/-- Both the rounded tilt and its upper balance surrogate have the entropy
coefficient `√(2 ln 2)`. -/
theorem lowRate_roundedTilt_slopes {b s : ℝ → ℝ}
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧
      |s x - b x| ≤ x ^ 4) :
    Tendsto (fun x => s x / x) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * Real.log 2))) ∧
    Tendsto (fun x => (s x + x ^ 4) / x) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * Real.log 2))) := by
  let a := Real.sqrt (2 * Real.log 2)
  let H := (2 * Real.log 2 + (32 / 9 : ℝ) * Real.log 2 ^ 2) / a
  have hTilt : ∀ᶠ x : ℝ in 𝓝[>] 0, |s x - a * x| ≤ (H + 1) * x ^ 3 := by
    filter_upwards [eventually_pos_and_log_pos, hchoice,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx h hxUnit
    have hb : |b x - a * x| ≤ H * x ^ 3 :=
      balanceDeficit_cubic_scale hx.1 hxUnit.le h.1 h.2.1 h.2.2.1
    have hx4 : x ^ 4 ≤ x ^ 3 := by
      simpa only [pow_succ x 3] using mul_le_of_le_one_right (pow_nonneg hx.1.le 3) hxUnit.le
    calc
      |s x - a * x| = |(s x - b x) + (b x - a * x)| := by congr 1; ring
      _ ≤ |s x - b x| + |b x - a * x| := abs_add_le _ _
      _ ≤ x ^ 4 + H * x ^ 3 := add_le_add h.2.2.2 hb
      _ ≤ (H + 1) * x ^ 3 := by linarith only [hx4, show (H + 1) * x ^ 3 = x ^ 3 + H * x ^ 3 by ring]
  have hPlus : ∀ᶠ x : ℝ in 𝓝[>] 0, |s x + x ^ 4 - a * x| ≤ (H + 2) * x ^ 3 := by
    filter_upwards [eventually_pos_and_log_pos, hTilt,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx hs hxUnit
    have hx4 : x ^ 4 ≤ x ^ 3 := by
      simpa only [pow_succ x 3] using mul_le_of_le_one_right (pow_nonneg hx.1.le 3) hxUnit.le
    calc
      |s x + x ^ 4 - a * x| = |(s x - a * x) + x ^ 4| := by congr 1; ring
      _ ≤ |s x - a * x| + |x ^ 4| := abs_add_le _ _
      _ ≤ (H + 1) * x ^ 3 + x ^ 3 := by
        rw [abs_of_nonneg (pow_nonneg hx.1.le 4)]
        exact add_le_add hs hx4
      _ = (H + 2) * x ^ 3 := by ring
  exact ⟨div_tendsto_of_eventually_cubic_error hTilt, div_tendsto_of_eventually_cubic_error hPlus⟩

/-- The pole-degree contribution to the two-sided seed has normalized slope `1/c`. -/
theorem lowRate_poleDegreeRatio_div_tendsto {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      (x ^ 2 / ((k : ℝ) / (m : ℝ)) + (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹) / x)
      (𝓝[>] 0) (𝓝 (1 / c)) := by
  simpa only [add_zero, add_div] using
    (lowRateOuterRate_div_tendsto (zero_lt_two.trans hp) hc).add (lowRate_genusRatio_div_tendsto_zero hp)

/-- The lower-tail and two-sided multiplier seed rates have the stated leading
coefficients after taking the fixed-inner-parameter tower limit. -/
theorem lowRate_multiplierSeedCoefficients_tendsto {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    {b s : ℝ → ℝ}
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧
      |s x - b x| ≤ x ^ 4) :
    let a := Real.sqrt (2 * Real.log 2)
    let poleDegree := fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      x ^ 2 / ((k : ℝ) / (m : ℝ)) + (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
    let seedRate := fun (v : ℝ → ℝ) (x : ℝ) =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      ((k : ℝ) * (thetaUpper (s x) / 2) * (s x + x ^ 4 + v x) + ((k : ℝ) / (m : ℝ)) * γ) /
        (x ^ 2 * log2 (1 / x))
    Tendsto (seedRate (fun _ => 0)) (𝓝[>] 0) (𝓝 ((2 * Real.log 2) * p)) ∧
    Tendsto (seedRate poleDegree) (𝓝[>] 0) (𝓝 ((2 * Real.log 2 + a / c) * p)) := by
  intro a poleDegree seedRate
  have haSq : a ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hs, hbPlus⟩ := lowRate_roundedTilt_slopes hchoice
  have hθ := lowRate_thetaUpper_div_tendsto hs
  have hzero : Tendsto (fun x : ℝ => 0 / x) (𝓝[>] 0) (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  have hPole : Tendsto (fun x => poleDegree x / x) (𝓝[>] 0) (𝓝 (1 / c)) :=
    lowRate_poleDegreeRatio_div_tendsto hp hc
  have hLower : p * a * (a + 0) = (2 * Real.log 2) * p := by
    calc
      _ = a ^ 2 * p := by ring
      _ = _ := by rw [haSq]
  have hUpper : p * a * (a + 1 / c) = (2 * Real.log 2 + a / c) * p := by
    calc
      _ = (a ^ 2 + a / c) * p := by ring
      _ = _ := by rw [haSq]
  constructor
  · have h1 := lowRate_multiplierSeedCoefficient_tendsto hp hc hθ hbPlus hzero
    rw [hLower] at h1
    exact h1
  · have h2 := lowRate_multiplierSeedCoefficient_tendsto hp hc hθ hbPlus hPole
    rw [hUpper] at h2
    exact h2

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``multiplierSeedRate_eval, ``lowRate_seedLeadingTerm_tendsto,
      ``lowRate_seedGenusTerm_tendsto, ``lowRate_multiplierSeedCoefficient_tendsto,
      ``lowRate_thetaUpper_div_tendsto, ``lowRate_roundedTilt_slopes,
      ``lowRate_poleDegreeRatio_div_tendsto, ``lowRate_multiplierSeedCoefficients_tendsto] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
