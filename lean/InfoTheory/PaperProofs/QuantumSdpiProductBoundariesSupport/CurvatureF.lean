import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Odds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! Lemma 3(2) (properties of `F(s)`) and Theorem 2(3) (asymptotic sharpness and
numeric separation at `c = 0.95`, `n = 2`). -/

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- The repetition curvature transform `F(s) = ∫_0^1 r_s(u) du` on `[0, 1]`. -/
def curvatureF (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, binaryCurvature s u

theorem curvatureF_zero : curvatureF 0 = 0 := by
  simp [curvatureF, binaryCurvature]

theorem curvatureF_one : curvatureF 1 = 1 := by
  simp [curvatureF, binaryCurvature]

private theorem binaryCurvature_denom_pos {s u : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 < 1 - (1 - s) * u ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  nlinarith

private theorem binaryCurvature_continuousOn {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ContinuousOn (binaryCurvature s) (Set.Icc 0 1) :=
  continuousOn_const.div
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2)))
    (fun _ hv => (binaryCurvature_denom_pos hs hs1 hv.1 hv.2).ne')

private theorem binaryCurvature_zero_eq : binaryCurvature 0 = fun _ => 0 := by
  funext u; simp [binaryCurvature]

private theorem binaryCurvature_intervalIntegrable {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IntervalIntegrable (binaryCurvature s) volume 0 1 := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [binaryCurvature_zero_eq]; exact intervalIntegrable_const
  · exact (binaryCurvature_continuousOn hpos hs1).intervalIntegrable_of_Icc zero_le_one

/-- Lemma 3(2) explicit evaluation: for `s ∈ (0, 1)`,
`F(s) = (s / (2 √(1 - s))) * log ((1 + √(1 - s)) / (1 - √(1 - s)))`. -/
theorem curvatureF_explicit {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    curvatureF s = s / (2 * Real.sqrt (1 - s)) *
      Real.log ((1 + Real.sqrt (1 - s)) / (1 - Real.sqrt (1 - s))) := by
  set α := Real.sqrt (1 - s) with hα_def
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hα0 : 0 < α := Real.sqrt_pos.mpr h1s
  have hα1 : α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hαsq : α ^ 2 = 1 - s := Real.sq_sqrt h1s.le
  let G : ℝ → ℝ := fun u =>
    s / (2 * α) * (Real.log (1 + α * u) - Real.log (1 - α * u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (binaryCurvature s u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : 0 < 1 + α * u := by nlinarith [hu.1]
    have h2 : 0 < 1 - α * u := by nlinarith [hu.2]
    have hd1 : HasDerivAt (fun v => Real.log (1 + α * v)) (α / (1 + α * u)) u := by
      have hlin : HasDerivAt (fun v => 1 + α * v) α u := by
        simpa using ((hasDerivAt_id u).const_mul α).const_add (1 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hlin.log h1.ne'
    have hd2 : HasDerivAt (fun v => Real.log (1 - α * v)) (-α / (1 - α * u)) u := by
      have hlin : HasDerivAt (fun v => 1 - α * v) (-α) u := by
        simpa using ((hasDerivAt_id u).const_mul α).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hlin.log h2.ne'
    have hG := (hd1.sub hd2).const_mul (s / (2 * α))
    have hval : s / (2 * α) * (α / (1 + α * u) - -α / (1 - α * u)) =
        binaryCurvature s u := by
      unfold binaryCurvature
      have hprod : (1 + α * u) * (1 - α * u) = 1 - (1 - s) * u ^ 2 := by
        calc (1 + α * u) * (1 - α * u) = 1 - α ^ 2 * u ^ 2 := by ring
          _ = 1 - (1 - s) * u ^ 2 := by rw [hαsq]
      rw [← hprod]
      field_simp [hα0.ne', h1.ne', h2.ne']
      ring
    rwa [hval] at hG
  have hint := binaryCurvature_intervalIntegrable hs.le hs1.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = s / (2 * α) * Real.log ((1 + α) / (1 - α)) := by
    simp only [G, mul_one, Real.log_div (by linarith : (1 + α) ≠ 0) (by linarith : (1 - α) ≠ 0)]
  rw [curvatureF, hftc, hG0, sub_zero, hG1]

/-- Lemma 3(2): `F` is strictly increasing on `[0, 1]`. -/
theorem curvatureF_strictMonoOn : StrictMonoOn curvatureF (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, binaryCurvature s₁ u ≤ binaryCurvature s₂ u := by
    intro u hu
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁pos
    · simp only [binaryCurvature, zero_div]
      exact div_nonneg hs₂.1 (binaryCurvature_denom_pos (hlt.trans_le le_rfl) hs₂.2 hu.1 hu.2).le
    · have hs₂pos : 0 < s₂ := hs₁pos.trans hlt
      have hd1 := binaryCurvature_denom_pos hs₁pos hs₁.2 hu.1 hu.2
      have hd2 := binaryCurvature_denom_pos hs₂pos hs₂.2 hu.1 hu.2
      unfold binaryCurvature
      rw [div_le_div_iff₀ hd1 hd2]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith
  have hstrict : binaryCurvature s₁ (1 / 2) < binaryCurvature s₂ (1 / 2) := by
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁pos
    · simp only [binaryCurvature, zero_div]
      exact div_pos hlt (binaryCurvature_denom_pos hlt hs₂.2 (by norm_num) (by norm_num))
    · have hs₂pos : 0 < s₂ := hs₁pos.trans hlt
      have hd1 := binaryCurvature_denom_pos hs₁pos hs₁.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hd2 := binaryCurvature_denom_pos hs₂pos hs₂.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      unfold binaryCurvature
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
  have hcont1 : ContinuousOn (binaryCurvature s₁) (Set.Icc 0 1) := by
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁pos
    · rw [binaryCurvature_zero_eq]; exact continuousOn_const
    · exact binaryCurvature_continuousOn hs₁pos hs₁.2
  have hcont2 : ContinuousOn (binaryCurvature s₂) (Set.Icc 0 1) :=
    binaryCurvature_continuousOn (lt_of_le_of_lt hs₁.1 hlt) hs₂.2
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hcont1 hcont2 (fun u hu => hle u (Set.Ioc_subset_Icc_self hu))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hstrict⟩

/-- Lemma 3(2): asymptotic expansion `F(s) = (s / 2) * log (4 / s) + O(s^2 * log (1 / s))`
as `s → 0⁺`. -/
theorem curvatureF_asymptotic :
    (fun s : ℝ => curvatureF s - (s / 2) * Real.log (4 / s)) =O[𝓝[>] 0]
      (fun s : ℝ => s ^ 2 * Real.log (1 / s)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
        fun s hs hpos => ⟨hpos, hs⟩)
  filter_upwards [hev] with s hs
  have hs0 : 0 < s := hs.1
  have hs4 : s < 1 / 4 := hs.2
  have hs1 : s < 1 := by linarith
  set α := Real.sqrt (1 - s)
  have hαsq : α ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hα_ge : 1 - s ≤ α := by
    have h1 : (1 - s) ^ 2 ≤ 1 - s := by nlinarith
    exact (Real.le_sqrt (by linarith) (by linarith)).mpr h1
  have hα_le : α ≤ 1 - s / 2 := by
    have h1 : 1 - s ≤ (1 - s / 2) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have h1α_ge : s / 2 ≤ 1 - α := by linarith
  have h1α_le : 1 - α ≤ s := by linarith
  have h1pα_ge : 2 - s ≤ 1 + α := by linarith
  have h1pα_le : 1 + α ≤ 2 := by linarith
  -- Exact identity: (1 + α) / (1 - α) = (1 + α)^2 / s
  have hfrac : (1 + α) / (1 - α) = (1 + α) ^ 2 / s := by
    have : (1 + α) * (1 - α) = s := by nlinarith [hαsq]
    field_simp [h1α_pos.ne', hs0.ne']
    nlinarith
  have hlog_eq : Real.log ((1 + α) / (1 - α)) =
      Real.log (4 / s) + 2 * Real.log ((1 + α) / 2) := by
    rw [hfrac, Real.log_div (by positivity) hs0.ne', Real.log_div (by norm_num) hs0.ne',
      Real.log_pow, Real.log_div (by linarith) (by norm_num)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; ring
  -- Bound |log((1+α)/2)| ≤ s
  have hlog_alpha_neg : Real.log ((1 + α) / 2) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hlog_alpha_lb : -s ≤ Real.log ((1 + α) / 2) := by
    have hratio : 1 - s / 2 ≤ (1 + α) / 2 := by linarith
    have h1 : 1 - ((1 + α) / 2)⁻¹ ≤ Real.log ((1 + α) / 2) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : ((1 + α) / 2)⁻¹ ≤ 1 + s := by
      rw [inv_le_comm₀ (by linarith) (by linarith)]
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  -- Bound 0 ≤ 1/α - 1 ≤ 2s
  have hinv_ge : 0 ≤ 1 / α - 1 := by
    rw [sub_nonneg, le_div_iff₀ hα_pos]; linarith
  have hinv_le : 1 / α - 1 ≤ 2 * s := by
    rw [sub_le_iff_le_add, div_le_iff₀ hα_pos]; nlinarith
  -- Bound log(1/s) ≥ log 4 > 1
  have hlog1s : 1 < Real.log (1 / s) := by
    have h4lt : (4 : ℝ) < 1 / s := (lt_div_iff₀ hs0).mpr (by linarith)
    have hle : Real.log 4 < Real.log (1 / s) := Real.log_lt_log (by norm_num) h4lt
    have hexp : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9; linarith
    have h1lt4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
    linarith
  have hlog4s : Real.log (4 / s) ≤ 2 * Real.log (1 / s) := by
    rw [show (4 : ℝ) / s = 4 * (1 / s) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h4le : Real.log 4 ≤ Real.log (1 / s) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hs0).mpr (by linarith))
    linarith
  have hlog4s_pos : 0 < Real.log (4 / s) := Real.log_pos ((one_lt_div hs0).mpr (by linarith))
  -- Combine into |F(s) - (s/2) log(4/s)| ≤ 4 s^2 log(1/s)
  rw [curvatureF_explicit hs0 hs1, hlog_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (sq_pos_of_pos hs0) (by linarith))]
  have hsplit : s / (2 * α) * (Real.log (4 / s) + 2 * Real.log ((1 + α) / 2)) -
      s / 2 * Real.log (4 / s) =
      (s / 2) * (1 / α - 1) * Real.log (4 / s) +
      (s / α) * Real.log ((1 + α) / 2) := by
    field_simp [hα_pos.ne']
    ring
  rw [hsplit]
  have hterm1 : |(s / 2) * (1 / α - 1) * Real.log (4 / s)| ≤ 2 * s ^ 2 * Real.log (1 / s) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hinv_ge) hlog4s_pos.le)]
    have h1 : (s / 2) * (1 / α - 1) ≤ s ^ 2 := by nlinarith
    nlinarith
  have hterm2 : |(s / α) * Real.log ((1 + α) / 2)| ≤ 2 * s ^ 2 * Real.log (1 / s) := by
    rw [abs_mul, abs_of_pos (div_pos hs0 hα_pos), abs_of_nonpos hlog_alpha_neg]
    have h1 : s / α ≤ 2 * s := by rw [div_le_iff₀ hα_pos]; nlinarith
    have h2 : -Real.log ((1 + α) / 2) ≤ s := by linarith
    have h3 : (s / α) * (-Real.log ((1 + α) / 2)) ≤ 2 * s ^ 2 := by nlinarith
    nlinarith
  calc |(s / 2) * (1 / α - 1) * Real.log (4 / s) + (s / α) * Real.log ((1 + α) / 2)|
      ≤ |(s / 2) * (1 / α - 1) * Real.log (4 / s)| + |(s / α) * Real.log ((1 + α) / 2)| :=
        abs_add_le _ _
    _ ≤ 2 * s ^ 2 * Real.log (1 / s) + 2 * s ^ 2 * Real.log (1 / s) := add_le_add hterm1 hterm2
    _ = 4 * (s ^ 2 * Real.log (1 / s)) := by ring

/-- Lemma 3(2): `F` is continuous on `[0, 1]`. -/
theorem curvatureF_continuousOn : ContinuousOn curvatureF (Set.Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · -- Continuity at 0 from the asymptotic bound
    rw [ContinuousWithinAt, curvatureF_zero]
    have hbigO := curvatureF_asymptotic
    have hlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t : ℝ => (t / 2) * Real.log (4 / t)) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Tendsto (fun t : ℝ => (t / 2) * Real.log 4 - (1 / 2) * (t * Real.log t))
          (𝓝[>] 0) (𝓝 ((0 / 2) * Real.log 4 - (1 / 2) * 0)) :=
        ((continuous_id.div_const 2 |>.mul continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds).sub
          (hlog.const_mul (1 / 2))
      have h4' : Tendsto (fun t : ℝ => (t / 2) * Real.log 4 - (1 / 2) * (t * Real.log t))
          (𝓝[>] 0) (𝓝 0) := by simpa using h4
      refine h4'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi] at ht
      rw [Real.log_div (by norm_num) ht.ne']; ring
    have h2 : Tendsto (fun t : ℝ => t ^ 2 * Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ => (-t) * (t * Real.log t)) (𝓝[>] 0) (𝓝 ((-0) * 0)) :=
        ((continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds).mul hlog
      have hmul' : Tendsto (fun t : ℝ => (-t) * (t * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hmul
      refine hmul'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi] at ht
      rw [one_div, Real.log_inv]; ring
    have h3 : Tendsto (fun t : ℝ => curvatureF t - (t / 2) * Real.log (4 / t)) (𝓝[>] 0) (𝓝 0) :=
      hbigO.trans_tendsto h2
    have hpos : Tendsto curvatureF (𝓝[>] 0) (𝓝 0) := by
      simpa using h3.add h1
    rw [Metric.tendsto_nhdsWithin_nhds] at hpos ⊢
    intro ε hε
    rcases hpos ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [curvatureF_zero] using hε
    · exact h ht0 hdist
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · -- Continuity at 1: for s ∈ (0, 1], 1 - F(s) = ∫_0^1 (1 - s)(1 - u^2)/(1 - (1-s)u^2) du ≤ √(1 - s) * ...
      -- Even simpler: for s ∈ (1/2, 1], F(s) = (s / (2 √(1-s))) log((1+√(1-s))/(1-√(1-s))) → 1
      -- Actually, even easier: for u ∈ [0, 1], 0 ≤ 1 - r_s(u) = (1-s)(1-u^2)/(1-(1-s)u^2) ≤ (1-s)/s!
      rw [ContinuousWithinAt, curvatureF_one]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have ht1 : 1 - t < min (1 / 2) (ε / 2) := by
        have := abs_lt.mp hdist; linarith [ht.2]
      have ht_half : 1 / 2 < t := by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
      have ht_pos : 0 < t := by linarith
      have hle1 : curvatureF t ≤ 1 := by
        rw [← curvatureF_one]
        exact curvatureF_strictMonoOn.monotoneOn ht ⟨by norm_num, le_rfl⟩ ht.2
      have hlb : 1 - (1 - t) / t ≤ curvatureF t := by
        have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 - (1 - t) / t ≤ binaryCurvature t u := by
          intro u hu
          have hd := binaryCurvature_denom_pos ht_pos ht.2 hu.1 hu.2
          have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have hdge : t ≤ 1 - (1 - t) * u ^ 2 := by
            have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
            nlinarith
          have h1 : 1 - binaryCurvature t u = (1 - t) * (1 - u ^ 2) / (1 - (1 - t) * u ^ 2) := by
            unfold binaryCurvature; field_simp [hd.ne']; ring
          have h2 : (1 - t) * (1 - u ^ 2) / (1 - (1 - t) * u ^ 2) ≤ (1 - t) / t := by
            rw [div_le_div_iff₀ hd ht_pos, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u, ht.2]) h1mt
          linarith
        have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (binaryCurvature_intervalIntegrable ht.1 ht.2) hpt
        simpa [curvatureF] using this
      rw [abs_of_nonpos (by linarith)]
      have hlt : (1 - t) / t < ε := by
        rw [div_lt_iff₀ ht_pos]
        have : 1 - t < ε / 2 := lt_of_lt_of_le ht1 (min_le_right _ _)
        nlinarith
      linarith
    · -- Continuity on (0, 1) from explicit formula
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hα0 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
      have hα1 : Real.sqrt (1 - s) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      have hcont_at : ContinuousAt (fun t : ℝ =>
          t / (2 * Real.sqrt (1 - t)) *
            Real.log ((1 + Real.sqrt (1 - t)) / (1 - Real.sqrt (1 - t)))) s := by
        have hsqrt : ContinuousAt (fun t : ℝ => Real.sqrt (1 - t)) s :=
          Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
        have hfac1 : ContinuousAt (fun t : ℝ => t / (2 * Real.sqrt (1 - t))) s :=
          continuousAt_id.div (continuousAt_const.mul hsqrt) (mul_ne_zero two_ne_zero hα0.ne')
        have hquot : ContinuousAt (fun t : ℝ => (1 + Real.sqrt (1 - t)) / (1 - Real.sqrt (1 - t))) s :=
          (continuousAt_const.add hsqrt).div (continuousAt_const.sub hsqrt) (sub_pos.mpr hα1).ne'
        have hqpos : (1 + Real.sqrt (1 - s)) / (1 - Real.sqrt (1 - s)) ≠ 0 :=
          (div_pos (by linarith) (sub_pos.mpr hα1)).ne'
        exact hfac1.mul (hquot.log hqpos)
      refine (hcont_at.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩] with t ht
      exact (curvatureF_explicit ht.1 ht.2).symm

/-- Rational lower and upper bounds for `log((1 + x) / (1 - x))` via `2 ∑_{k < N} x^(2k+1)/(2k+1)`
and the geometric tail `2 x^(2N+1) / ((2N+1)(1 - x^2))`. -/
private theorem log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) +
        2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
  have h1 : (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) := by
    have h := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div hx0 hx1 N) (by norm_num : (0 : ℝ) ≤ 2)
    rw [Finset.mul_sum] at h
    have h2' : (2 : ℝ) * (1 / 2 * Real.log ((1 + x) / (1 - x))) = Real.log ((1 + x) / (1 - x)) := by ring
    rw [h2'] at h
    simpa [mul_div_assoc] using h
  -- Upper bound via FTC: log((1+x)/(1-x)) - ∑_{k<N} 2 x^{2k+1}/(2k+1) = ∫_0^x 2 t^{2N} / (1 - t^2) dt
  -- ≤ ∫_0^x 2 t^{2N} / (1 - x^2) dt = 2 x^{2N+1} / ((2N+1)(1 - x^2))
  have h2 : Real.log ((1 + x) / (1 - x)) -
      (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
    let g : ℝ → ℝ := fun t =>
      Real.log ((1 + t) / (1 - t)) -
        ∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    let g' : ℝ → ℝ := fun t => 2 * t ^ (2 * N) / (1 - t ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt g (g' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := sub_pos.mpr ht1
      have hlogd : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
        have hrew : ∀ᶠ u in 𝓝 t, Real.log ((1 + u) / (1 - u)) =
            Real.log (1 + u) - Real.log (1 - u) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨(by linarith [ht.1] : -1 < t), ht1⟩] with u hu
          exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
        have hd1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1p.ne'
        have hd2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1m.ne'
        have hsub := (hd1.sub hd2).congr_of_eventuallyEq hrew
        have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
          have : 1 - t ^ 2 ≠ 0 := by nlinarith
          field_simp [h1p.ne', h1m.ne', this]; ring
        rwa [hval] at hsub
      have hsumd : HasDerivAt (fun u => ∑ k ∈ Finset.range N, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          (∑ k ∈ Finset.range N, 2 * t ^ (2 * k)) t := by
        have hterm : ∀ k ∈ Finset.range N,
            HasDerivAt (fun u : ℝ => 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
              (2 * t ^ (2 * k)) t := by
          intro k _
          have hp := (hasDerivAt_pow (2 * k + 1) t).const_mul (2 : ℝ) |>.div_const (2 * k + 1 : ℝ)
          have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
          have heq : 2 * (↑(2 * k + 1) * t ^ (2 * k + 1 - 1)) / (2 * k + 1 : ℝ) =
              2 * t ^ (2 * k) := by
            push_cast
            field_simp [hne]
          rwa [heq] at hp
        exact HasDerivAt.fun_sum hterm
      have htot := hlogd.sub hsumd
      have hgeom : 2 / (1 - t ^ 2) - ∑ k ∈ Finset.range N, 2 * t ^ (2 * k) = g' t := by
        have hgs : ∑ k ∈ Finset.range N, (t ^ 2) ^ k = (1 - (t ^ 2) ^ N) / (1 - t ^ 2) := by
          have := geom_sum_eq (show t ^ 2 ≠ 1 by nlinarith [ht.1, ht1]) N
          rw [this, ← neg_sub 1 ((t ^ 2) ^ N), ← neg_sub 1 (t ^ 2), neg_div_neg_eq]
        have hsum_eq : ∑ k ∈ Finset.range N, 2 * t ^ (2 * k) =
            2 * ∑ k ∈ Finset.range N, (t ^ 2) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
        rw [hsum_eq, hgs]
        dsimp [g']
        rw [← pow_mul]
        have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
        field_simp [h1t2]
        ring
      rwa [hgeom] at htot
    have hcont : ContinuousOn g' (Set.Icc 0 x) :=
      (continuousOn_const.mul (continuousOn_pow (2 * N))).div
        (continuousOn_const.sub (continuousOn_pow 2))
        (fun u hu => by
          have hu1 : u < 1 := lt_of_le_of_lt hu.2 hx1
          have hsq : u ^ 2 < 1 := by nlinarith [hu.1]
          exact (sub_pos.mpr hsq).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hx0)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    change g x ≤ _
    rw [← hftc]
    have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) x, g' t ≤ 2 * t ^ (2 * N) / (1 - x ^ 2) := by
      intro t ht
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have h1t2 : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg ht.1 _)) h1x2 h1t2
    have hupper : ∫ t in (0 : ℝ)..x, 2 * t ^ (2 * N) / (1 - x ^ 2) =
        2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ => 2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)))
            (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
        intro t _
        have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul (2 : ℝ)).div_const
          ((2 * N + 1 : ℝ) * (1 - x ^ 2))
        have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
        have heq : 2 * (↑(2 * N + 1) * t ^ (2 * N + 1 - 1)) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) =
            2 * t ^ (2 * N) / (1 - x ^ 2) := by
          push_cast; field_simp [hne]
        rwa [heq] at hp
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.mul (continuous_pow (2 * N))).div_const (1 - x ^ 2)).continuousOn.intervalIntegrable_of_Icc hx0)
      simpa [zero_pow (Nat.succ_ne_zero _)] using hftc2
    rw [← hupper]
    exact intervalIntegral.integral_mono_on hx0 (hcont.intervalIntegrable_of_Icc hx0)
      (((continuous_const.mul (continuous_pow (2 * N))).div_const (1 - x ^ 2)).continuousOn.intervalIntegrable_of_Icc hx0)
      hle_pt
  exact ⟨h1, sub_le_iff_le_add'.mp h2⟩

/-- Theorem 2(3) numeric separation at `c = 0.95`, `n = 2` (eq. (11)). -/
theorem pureBinaryCq_numeric_separation :
    let δ : ℝ := 1 - (0.95 : ℝ) ^ 2
    (0.187998 : ℝ) < curvatureF δ ∧ curvatureF δ < 0.187999 ∧
    (0.295728 : ℝ) < curvatureF (scalarRepetition 2 δ) ∧
      curvatureF (scalarRepetition 2 δ) < 0.295729 ∧
    (0.305326 : ℝ) < curvatureF (1 - (0.95 : ℝ) ^ 4) ∧
      curvatureF (1 - (0.95 : ℝ) ^ 4) < 0.305327 ∧
    (0.316496 : ℝ) < scalarRepetition 2 (curvatureF δ) := by
  -- Use the identity log((1+x)/(1-x)) = 2 log((1+y)/(1-y))? Even simpler:
  -- For x = 0.95, (1+x)/(1-x) = 39 = 39/1; write 39 = (5/4)^16 * ... or split as
  -- log(39) = 3 * log(3) + log(13/9), where 3 = (1+1/2)/(1-1/2) and 13/9 = (1+2/11)/(1-2/11)!
  -- That converges in just 6 terms!
  have hlog3 := log_one_add_div_one_sub_bounds (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at hlog3
  have hlog13_9 := log_one_add_div_one_sub_bounds (x := (2 / 11 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at hlog13_9
  have h39 : Real.log 39 = 3 * Real.log 3 + Real.log (13 / 9) := by
    rw [show (39 : ℝ) = 3 ^ 3 * (13 / 9) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hlog39_lo : (3.663561 : ℝ) < Real.log 39 := by linarith [hlog3.1, hlog13_9.1]
  have hlog39_hi : Real.log 39 < (3.663562 : ℝ) := by linarith [hlog3.2, hlog13_9.2]
  -- Evaluate F(δ) where δ = 1 - 0.95^2 = 0.0975, √(1-δ) = 0.95, (1+0.95)/(1-0.95) = 39
  have hF1 : curvatureF (1 - (0.95 : ℝ) ^ 2) =
      (1 - (0.95 : ℝ) ^ 2) / (2 * 0.95) * Real.log 39 := by
    rw [curvatureF_explicit (by norm_num) (by norm_num)]
    have hsq : Real.sqrt (1 - (1 - (0.95 : ℝ) ^ 2)) = 0.95 := by
      rw [sub_sub_cancel, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hF1_lo : (0.187998 : ℝ) < curvatureF (1 - (0.95 : ℝ) ^ 2) := by rw [hF1]; linarith
  have hF1_hi : curvatureF (1 - (0.95 : ℝ) ^ 2) < 0.187999 := by rw [hF1]; linarith
  -- Evaluate f_2(F(δ)) > 0.316496
  have hf2_F1 : (0.316496 : ℝ) < scalarRepetition 2 (curvatureF (1 - (0.95 : ℝ) ^ 2)) := by
    unfold scalarRepetition
    norm_num
    rw [lt_div_iff₀ (by linarith)]
    linarith
  -- Evaluate F(1 - 0.95^4): √(1 - (1 - 0.95^4)) = 0.95^2 = 0.9025,
  -- (1 + 0.9025)/(1 - 0.9025) = 761/39.
  -- Note 761/39 = 20 * (761/780) = 2^2 * 5 * (761/780)
  -- Easier: 761/39 = 3^2 * 2 * (761/702), where 2 = (1+1/3)/(1-1/3) and 761/702 = (1+59/1463)/(1-59/1463)!
  have hlog2 := log_one_add_div_one_sub_bounds (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at hlog2
  have hlog_rem2 := log_one_add_div_one_sub_bounds (x := (59 / 1463 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hlog_rem2
  have h761 : Real.log (761 / 39) = 2 * Real.log 3 + Real.log 2 + Real.log (761 / 702) := by
    rw [show (761 / 39 : ℝ) = 3 ^ 2 * 2 * (761 / 702) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hF2 : curvatureF (1 - (0.95 : ℝ) ^ 4) =
      (1 - (0.95 : ℝ) ^ 4) / (2 * (0.95 : ℝ) ^ 2) * Real.log (761 / 39) := by
    rw [curvatureF_explicit (by norm_num) (by norm_num)]
    have hsq : Real.sqrt (1 - (1 - (0.95 : ℝ) ^ 4)) = (0.95 : ℝ) ^ 2 := by
      rw [sub_sub_cancel, show (0.95 : ℝ) ^ 4 = ((0.95 : ℝ) ^ 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hF2_lo : (0.305326 : ℝ) < curvatureF (1 - (0.95 : ℝ) ^ 4) := by
    rw [hF2, h761]; linarith [hlog3.1, hlog2.1, hlog_rem2.1]
  have hF2_hi : curvatureF (1 - (0.95 : ℝ) ^ 4) < 0.305327 := by
    rw [hF2, h761]; linarith [hlog3.2, hlog2.2, hlog_rem2.2]
  -- Evaluate F(f_2(δ)): f_2(0.0975) = 0.195 / 1.0975 = 78/439.
  -- 1 - 78/439 = 361/439. Let α = √(361/439) = 19/√439.
  -- Notice 0.9068255 < α < 0.9068256 (check 0.9068255^2 * 439 < 361 < 0.9068256^2 * 439).
  -- Since F is strictly increasing, we can sandwich s = 78/439 between two rational squares
  -- 1 - α_hi^2 < 78/439 < 1 - α_lo^2!
  -- Specifically, α_lo = 9068255/10000000 and α_hi = 9068256/10000000:
  -- Wait: F(1 - α_hi^2) < F(78/439) < F(1 - α_lo^2)!
  -- Even cleaner: 1 - α^2 = 78/439, so F(78/439) = (78/439) / (2 α) * log((1+α)/(1-α)).
  -- And (1+α_lo)/(1-α_lo) < (1+α)/(1-α) < (1+α_hi)/(1-α_hi) with α_lo = 0.906825, α_hi = 0.906826!
  have hs_val : scalarRepetition 2 (1 - (0.95 : ℝ) ^ 2) = 78 / 439 := by
    unfold scalarRepetition; norm_num
  set α := Real.sqrt (1 - (78 / 439 : ℝ))
  have hα_lo : (0.9068205 : ℝ) < α := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hα_hi : α < (0.9068206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_lo : (3813641 / 186359 : ℝ) < (1 + α) / (1 - α) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hq_hi : (1 + α) / (1 - α) < (9534103 / 465897 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog3_lo : (1.0986122 : ℝ) < Real.log 3 := by linarith only [hlog3.1]
  have hlog3_hi : Real.log 3 < (1.0986123 : ℝ) := by linarith only [hlog3.2]
  have hlog2_lo : (0.6931471 : ℝ) < Real.log 2 := by linarith only [hlog2.1]
  have hlog2_hi : Real.log 2 < (0.6931472 : ℝ) := by linarith only [hlog2.2]
  have hlog_qlo_rem := log_one_add_div_one_sub_bounds
    (x := (459179 / 7168103 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hlog_qlo_rem
  have hlog_qhi_rem := log_one_add_div_one_sub_bounds
    (x := (1147957 / 17920249 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hlog_qhi_rem
  have hqlo_r : (0.1282929 : ℝ) < Real.log (3813641 / 3354462) := by linarith only [hlog_qlo_rem.1]
  have hqhi_r : Real.log (9534103 / 8386146) < (0.1282942 : ℝ) := by linarith only [hlog_qhi_rem.2]
  have hlog_qlo : Real.log (3813641 / 186359) =
      2 * Real.log 3 + Real.log 2 + Real.log (3813641 / 3354462) := by
    rw [show (3813641 / 186359 : ℝ) = 3 ^ 2 * 2 * (3813641 / 3354462) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hlog_qhi : Real.log (9534103 / 465897) =
      2 * Real.log 3 + Real.log 2 + Real.log (9534103 / 8386146) := by
    rw [show (9534103 / 465897 : ℝ) = 3 ^ 2 * 2 * (9534103 / 8386146) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hlogα_lo : (3.018664 : ℝ) < Real.log ((1 + α) / (1 - α)) := by
    have h1 := Real.log_lt_log (by norm_num) hq_lo
    rw [hlog_qlo] at h1
    linarith only [h1, hlog3_lo, hlog2_lo, hqlo_r]
  have hlogα_hi : Real.log ((1 + α) / (1 - α)) < (3.0186661 : ℝ) := by
    have h1 := Real.log_lt_log (div_pos (by linarith only [hα_lo]) (by linarith only [hα_hi])) hq_hi
    rw [hlog_qhi] at h1
    linarith only [h1, hlog3_hi, hlog2_hi, hqhi_r]
  have hF_rep_eq : curvatureF (scalarRepetition 2 (1 - (0.95 : ℝ) ^ 2)) =
      (78 / 439 : ℝ) / (2 * α) * Real.log ((1 + α) / (1 - α)) := by
    rw [hs_val, curvatureF_explicit (by norm_num) (by norm_num)]
  have hF_rep_lo : (0.295728 : ℝ) < curvatureF (scalarRepetition 2 (1 - (0.95 : ℝ) ^ 2)) := by
    rw [hF_rep_eq]
    have h1 : (78 / 439 : ℝ) / (2 * 0.9068206) < (78 / 439 : ℝ) / (2 * α) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith only [hα_lo]) (by linarith only [hα_hi])
    nlinarith only [h1, hlogα_lo]
  have hF_rep_hi : curvatureF (scalarRepetition 2 (1 - (0.95 : ℝ) ^ 2)) < 0.295729 := by
    rw [hF_rep_eq]
    have h1 : (78 / 439 : ℝ) / (2 * α) < (78 / 439 : ℝ) / (2 * 0.9068205) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hα_lo])
    have h2 : (0 : ℝ) < (78 / 439 : ℝ) / (2 * α) :=
      div_pos (by norm_num) (by linarith only [hα_lo])
    nlinarith only [h1, h2, hlogα_hi, hlogα_lo]
  exact ⟨hF1_lo, hF1_hi, hF_rep_lo, hF_rep_hi, hF2_lo, hF2_hi, hf2_F1⟩

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
