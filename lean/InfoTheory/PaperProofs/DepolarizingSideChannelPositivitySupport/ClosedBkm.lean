import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Module 2a: Closed-Form Complementary BKM Metrics and `ψ`-Bounds (Lemma 2)

Formalizes **Lemma 2 (`lem:closed-bkm`)** of `depolarizing-side-channel-positivity`:
1. Pauli matrices, qubit depolarizing channel `depolApply p`, complementary channel
   `depolCompApply p`, and Bloch state `blochStateZ r = (I + r Z)/2`.
2. Integral function `psiFn x = ∫_{0}^{1} (1 - s^2 x)⁻¹ ds = artanh(√x)/√x`, its log-derivative
   `phiFn x = psiDeriv x / psiFn x`, and all three elementary bounds:
   - (a) `phiFn_strictMonoOn`: `φ` is strictly increasing on `[0, 1)`;
   - (b) `phiFn_le`: `φ(x) ≤ 1 / (3(1 - x))` on `[0, 1)`;
   - (c) `psiFn_le_rpow`, `phiFn_ge`, `logMean_ge_rpow`: `ψ(x) ≤ (1 - x)^{-1/3}`,
     `φ(x) ≥ ((1 - x)^{-2/3} - 1)/(2x)`, and `L(x, y) ≥ (xy)^{1/3}((x+y)/2)^{1/3}`.
3. Exact closed-form receiver and environment BKM metrics `bkm_depol_Z`, `bkm_depol_X`,
   `bkm_depolComp_Z`, `bkm_depolComp_X`, and `bkm_depolComp_three_quarters`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Elementary `ψ` and `φ` Function Bounds (Lemma 2, Part 2) -/

/-- `ψ(x) = ∫_{0}^{1} (1 - s^2 x)⁻¹ ds` (equals `artanh(√x)/√x` on `(0, 1)` and `1` at `0`). -/
def psiFn (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s ^ 2 * x)⁻¹

/-- First derivative `ψ'(x) = ∫_{0}^{1} s^2 (1 - s^2 x)⁻² ds`. -/
def psiDeriv (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹

/-- Second derivative `ψ''(x) = 2 ∫_{0}^{1} s^4 (1 - s^2 x)⁻³ ds`. -/
def psiDeriv2 (x : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..1, s ^ 4 * ((1 - s ^ 2 * x) ^ 3)⁻¹

/-- Log-derivative `φ(x) = ψ'(x) / ψ(x)`. -/
def phiFn (x : ℝ) : ℝ :=
  psiDeriv x / psiFn x

lemma psiFn_zero : psiFn 0 = 1 := by
  simp [psiFn]

private lemma one_sub_sq_mul_pos {x s : ℝ} (hx1 : x < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 - s ^ 2 * x := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs2nn : 0 ≤ s ^ 2 := sq_nonneg s
  rcases le_total x 0 with hxle | hxge
  · nlinarith
  · nlinarith

lemma psiFn_pos {x : ℝ} (hx1 : x < 1) : 0 < psiFn x := by
  have hcont : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
      fun s hs => (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'
  have hge : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 + |x|)⁻¹ ≤ (1 - s ^ 2 * x)⁻¹ := by
    intro s hs
    refine inv_anti₀ (one_sub_sq_mul_pos hx1 hs.1 hs.2) ?_
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hxabs : -s ^ 2 * x ≤ |x| := by
      have : |s ^ 2 * x| ≤ |x| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        nlinarith [abs_nonneg x]
      linarith [(abs_le.mp this).1]
    linarith
  have hle : (1 + |x|)⁻¹ ≤ psiFn x := by
    have h1 : (1 + |x|)⁻¹ = ∫ _ in (0 : ℝ)..1, (1 + |x|)⁻¹ := by
      simp [intervalIntegral.integral_const]
    rw [h1]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc zero_le_one) hge
  exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) hle

/-- Explicit logarithmic formula `ψ(x) = ln((1 + √x)/(1 - √x)) / (2√x)` for `x ∈ (0, 1)`. -/
lemma psiFn_eq_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    psiFn x = Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)) / (2 * Real.sqrt x) := by
  set α := Real.sqrt x with hα_def
  have hα0 : 0 < α := Real.sqrt_pos.mpr hx0
  have hα1 : α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hαsq : α ^ 2 = x := Real.sq_sqrt hx0.le
  let G : ℝ → ℝ := fun s => (Real.log (1 + α * s) - Real.log (1 - α * s)) / (2 * α)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - s ^ 2 * x)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : 0 < 1 + α * s := by nlinarith [hs.1]
    have h2 : 0 < 1 - α * s := by nlinarith [hs.2]
    have hd1 : HasDerivAt (fun v => Real.log (1 + α * v)) (α / (1 + α * s)) s := by
      have hlin : HasDerivAt (fun v => 1 + α * v) α s := by
        simpa using ((hasDerivAt_id s).const_mul α).const_add (1 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hlin.log h1.ne'
    have hd2 : HasDerivAt (fun v => Real.log (1 - α * v)) (-α / (1 - α * s)) s := by
      have hlin : HasDerivAt (fun v => 1 - α * v) (-α) s := by
        simpa using ((hasDerivAt_id s).const_mul α).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hlin.log h2.ne'
    have hG := (hd1.sub hd2).div_const (2 * α)
    convert hG using 1
    have hprod : (1 + α * s) * (1 - α * s) = 1 - s ^ 2 * x := by
      calc (1 + α * s) * (1 - α * s) = 1 - s ^ 2 * α ^ 2 := by ring
        _ = 1 - s ^ 2 * x := by rw [hαsq]
    rw [← hprod]
    field_simp [hα0.ne', h1.ne', h2.ne']
    ring
  have hcont : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
      fun s hs => (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'
  rw [psiFn, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp only [G, mul_zero, add_zero, sub_zero, Real.log_one, zero_div, mul_one,
    Real.log_div (by linarith : 1 + α ≠ 0) (by linarith : 1 - α ≠ 0)]

/-- Relation between logarithmic mean and `ψ`:
`L(x, y) = (x + y) / (2 * ψ(((x - y)/(x + y))^2))` for `x, y > 0`. -/
lemma logMean_eq_div_psiFn {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y = (x + y) / (2 * psiFn (((x - y) / (x + y)) ^ 2)) := by
  by_cases hxy : x = y
  · subst hxy
    simp [logMean_self, psiFn_zero]
  · have hc_pos : 0 < ((x - y) / (x + y)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hxy) (by linarith))
    have hc_lt : ((x - y) / (x + y)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos (by linarith))]
      nlinarith
    rw [psiFn_eq_log hc_pos hc_lt, Real.sqrt_sq_eq_abs]
    set c := |(x - y) / (x + y)| with hc_def
    have hc0 : 0 < c := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hxy) (by linarith))
    have hc1 : c < 1 := by
      rw [hc_def, abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
      constructor <;> linarith
    have hlog_eq : Real.log ((1 + c) / (1 - c)) = |Real.log (x / y)| := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hneg : (x - y) / (x + y) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hcval : c = (y - x) / (x + y) := by rw [hc_def, abs_of_neg hneg]; ring
        have hrat : (1 + c) / (1 - c) = y / x := by
          rw [hcval]
          have h1 : 1 + (y - x) / (x + y) = 2 * y / (x + y) := by field_simp [(by linarith : x + y ≠ 0)]; ring
          have h2 : 1 - (y - x) / (x + y) = 2 * x / (x + y) := by field_simp [(by linarith : x + y ≠ 0)]; ring
          rw [h1, h2]; field_simp [hx.ne', (by linarith : x + y ≠ 0)]
        rw [hrat, abs_of_neg (Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr hlt)),
          ← Real.log_inv, inv_div]
      · have hpos : 0 < (x - y) / (x + y) := div_pos (by linarith) (by linarith)
        have hcval : c = (x - y) / (x + y) := by rw [hc_def, abs_of_pos hpos]
        have hrat : (1 + c) / (1 - c) = x / y := by
          rw [hcval]
          have h1 : 1 + (x - y) / (x + y) = 2 * x / (x + y) := by field_simp [(by linarith : x + y ≠ 0)]; ring
          have h2 : 1 - (x - y) / (x + y) = 2 * y / (x + y) := by field_simp [(by linarith : x + y ≠ 0)]; ring
          rw [h1, h2]; field_simp [hy.ne', (by linarith : x + y ≠ 0)]
        rw [hrat, abs_of_pos (Real.log_pos ((one_lt_div hy).mpr hgt))]
    rw [hlog_eq, logMean_eq_div_log_div hx hy hxy]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hcval : c = (y - x) / (x + y) := by
        rw [hc_def, abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))]; ring
      have hln : Real.log (x / y) < 0 := Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr hlt)
      rw [abs_of_neg hln, hcval]
      field_simp [hln.ne, (by linarith : x + y ≠ 0), (by linarith : y - x ≠ 0)]
      ring
    · have hcval : c = (x - y) / (x + y) := by
        rw [hc_def, abs_of_pos (div_pos (by linarith) (by linarith))]
      have hln : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).mpr hgt)
      rw [abs_of_pos hln, hcval]
      field_simp [hln.ne', (by linarith : x + y ≠ 0), (by linarith : x - y ≠ 0)]

/-- Derivative of `ψ` on `(-∞, 1)`. -/
lemma psiFn_hasDerivAt {x : ℝ} (hx1 : x < 1) : HasDerivAt psiFn (psiDeriv x) x := by
  set ε : ℝ := (1 - x) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set δ : ℝ := min 1 ((1 - x) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hball : ∀ y ∈ Metric.ball x ε, ∀ s ∈ Set.Icc (0 : ℝ) 1, δ ≤ 1 - s ^ 2 * y := by
    intro y hy s hs
    have hy1 : y < x + ε := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hy)).2]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs2nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hxy : y < 1 - (1 - x) / 2 := by dsimp only [ε] at hy1; linarith
    rcases le_total y 0 with hyle | hyge
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (F := fun y s => (1 - s ^ 2 * y)⁻¹)
    (F' := fun y s => s ^ 2 * ((1 - s ^ 2 * y) ^ 2)⁻¹)
    (bound := fun _ => (δ ^ 2)⁻¹)
    (Metric.ball_mem_nhds x hε) ?_ ?_ ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
  · exact hmain.2
  · filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hcont : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * y)⁻¹) (Set.Icc 0 1) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
        fun s hs => (lt_of_lt_of_le hδ (hball y hy s hs)).ne'
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have hcont : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
        fun s hs => (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  · have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹) (Set.Icc 0 1) :=
      (continuousOn_pow 2).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2)
        fun s hs => pow_ne_zero 2 (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne')
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hpos : 0 < 1 - s ^ 2 * y := lt_of_lt_of_le hδ (hball y hy s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg s) (inv_nonneg.mpr (sq_nonneg _)))]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hinv : ((1 - s ^ 2 * y) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (hball y hy s ⟨hs.1.le, hs.2⟩) 2)
    calc s ^ 2 * ((1 - s ^ 2 * y) ^ 2)⁻¹ ≤ 1 * (δ ^ 2)⁻¹ :=
          mul_le_mul hs2 hinv (inv_nonneg.mpr (sq_nonneg _)) zero_le_one
      _ = (δ ^ 2)⁻¹ := one_mul _
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hpos : 0 < 1 - s ^ 2 * y := lt_of_lt_of_le hδ (hball y hy s ⟨hs.1.le, hs.2⟩)
    have hlin : HasDerivAt (fun z : ℝ => 1 - s ^ 2 * z) (-s ^ 2) y := by
      simpa using ((hasDerivAt_id y).const_mul (s ^ 2)).const_sub (1 : ℝ)
    convert hlin.inv hpos.ne' using 1
    ring

/-- Second derivative of `ψ` on `(-∞, 1)`. -/
lemma psiDeriv_hasDerivAt {x : ℝ} (hx1 : x < 1) : HasDerivAt psiDeriv (psiDeriv2 x) x := by
  set ε : ℝ := (1 - x) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set δ : ℝ := min 1 ((1 - x) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hball : ∀ y ∈ Metric.ball x ε, ∀ s ∈ Set.Icc (0 : ℝ) 1, δ ≤ 1 - s ^ 2 * y := by
    intro y hy s hs
    have hy1 : y < x + ε := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hy)).2]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs2nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hxy : y < 1 - (1 - x) / 2 := by dsimp only [ε] at hy1; linarith
    rcases le_total y 0 with hyle | hyge
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (F := fun y s => s ^ 2 * ((1 - s ^ 2 * y) ^ 2)⁻¹)
    (F' := fun y s => 2 * (s ^ 4 * ((1 - s ^ 2 * y) ^ 3)⁻¹))
    (bound := fun _ => 2 * (δ ^ 3)⁻¹)
    (Metric.ball_mem_nhds x hε) ?_ ?_ ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
  · have h2 := hmain.2
    rw [intervalIntegral.integral_const_mul] at h2
    exact h2
  · filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * ((1 - s ^ 2 * y) ^ 2)⁻¹) (Set.Icc 0 1) :=
      (continuousOn_pow 2).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2)
        fun s hs => pow_ne_zero 2 (lt_of_lt_of_le hδ (hball y hy s hs)).ne')
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹) (Set.Icc 0 1) :=
      (continuousOn_pow 2).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2)
        fun s hs => pow_ne_zero 2 (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne')
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  · have hcont : ContinuousOn (fun s : ℝ => 2 * (s ^ 4 * ((1 - s ^ 2 * x) ^ 3)⁻¹)) (Set.Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_pow 4).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3)
        fun s hs => pow_ne_zero 3 (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'))
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hpos : 0 < 1 - s ^ 2 * y := lt_of_lt_of_le hδ (hball y hy s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_of_nonneg (by positivity)]
    have hs4 : s ^ 4 ≤ 1 := by
      have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      nlinarith [sq_nonneg s]
    have hinv : ((1 - s ^ 2 * y) ^ 3)⁻¹ ≤ (δ ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le (hball y hy s ⟨hs.1.le, hs.2⟩) 3)
    have h1 : s ^ 4 * ((1 - s ^ 2 * y) ^ 3)⁻¹ ≤ 1 * (δ ^ 3)⁻¹ :=
      mul_le_mul hs4 hinv (inv_nonneg.mpr (pow_nonneg hpos.le 3)) zero_le_one
    linarith
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hpos : 0 < 1 - s ^ 2 * y := lt_of_lt_of_le hδ (hball y hy s ⟨hs.1.le, hs.2⟩)
    have hlin : HasDerivAt (fun z : ℝ => 1 - s ^ 2 * z) (-s ^ 2) y := by
      simpa using ((hasDerivAt_id y).const_mul (s ^ 2)).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun z : ℝ => (1 - s ^ 2 * z) ^ 2) (2 * (1 - s ^ 2 * y) * (-s ^ 2)) y := by
      have hm := hlin.mul hlin
      convert hm using 1
      · funext z; simp [Pi.mul_apply]; ring
      · ring
    have hinv := (hsq.inv (pow_ne_zero 2 hpos.ne')).const_mul (s ^ 2)
    convert hinv using 1
    field_simp [hpos.ne']

/-- **Lemma 2, Part 2(a)**: `φ(x) = ψ'(x) / ψ(x)` is strictly increasing on `[0, 1)`. -/
theorem phiFn_strictMonoOn : StrictMonoOn phiFn (Set.Ico 0 1) := by
  have hderiv_pos : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt phiFn ((psiDeriv2 x * psiFn x - psiDeriv x ^ 2) / psiFn x ^ 2) x ∧
      0 < (psiDeriv2 x * psiFn x - psiDeriv x ^ 2) / psiFn x ^ 2 := by
    intro x hx
    have hpsi_pos : 0 < psiFn x := psiFn_pos hx.2
    have hd : HasDerivAt phiFn ((psiDeriv2 x * psiFn x - psiDeriv x * psiDeriv x) / psiFn x ^ 2) x :=
      (psiDeriv_hasDerivAt hx.2).div (psiFn_hasDerivAt hx.2) hpsi_pos.ne'
    rw [← sq] at hd
    refine ⟨hd, div_pos ?_ (sq_pos_of_pos hpsi_pos)⟩
    -- Cauchy–Schwarz on `f(s) = (1 - s^2 x)^{-1/2}` and `g(s) = s^2 (1 - s^2 x)^{-3/2}`:
    -- `∫ (g(s) - t f(s))^2 ds ≥ 0` for all `t`, in particular at `t = psiDeriv x / psiFn x`!
    -- Even better: `psiDeriv2 x = 2 ∫ g^2`, so `psiDeriv2 x * psiFn x - psiDeriv x ^ 2 = ∫ g^2 * ∫ f^2 + (∫ g^2 * ∫ f^2 - (∫ fg)^2) > 0`!
    let f : ℝ → ℝ := fun s => (1 - s ^ 2 * x)⁻¹
    let g : ℝ → ℝ := fun s => s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹
    let h : ℝ → ℝ := fun s => s ^ 4 * ((1 - s ^ 2 * x) ^ 3)⁻¹
    have hcf : ContinuousOn f (Set.Icc 0 1) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
        fun s hs => (one_sub_sq_mul_pos hx.2 hs.1 hs.2).ne'
    have hcg : ContinuousOn g (Set.Icc 0 1) :=
      (continuousOn_pow 2).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2)
        fun s hs => pow_ne_zero 2 (one_sub_sq_mul_pos hx.2 hs.1 hs.2).ne')
    have hch : ContinuousOn h (Set.Icc 0 1) :=
      (continuousOn_pow 4).mul (ContinuousOn.inv₀
        ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 3)
        fun s hs => pow_ne_zero 3 (one_sub_sq_mul_pos hx.2 hs.1 hs.2).ne')
    have hcs : (psiDeriv x) ^ 2 ≤ (∫ s in (0 : ℝ)..1, h s) * psiFn x := by
      let t := psiDeriv x / psiFn x
      have hquad_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (h s - 2 * t * g s + t ^ 2 * f s) := by
        refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
        have hpos := one_sub_sq_mul_pos hx.2 hs.1 hs.2
        have hsq : h s - 2 * t * g s + t ^ 2 * f s =
            (s ^ 2 * (1 - s ^ 2 * x)⁻¹ - t) ^ 2 * (1 - s ^ 2 * x)⁻¹ := by
          dsimp only [f, g, h]; field_simp [hpos.ne']; ring
        rw [hsq]; positivity
      have hlin : ∫ s in (0 : ℝ)..1, (h s - 2 * t * g s + t ^ 2 * f s) =
          (∫ s in (0 : ℝ)..1, h s) - 2 * t * psiDeriv x + t ^ 2 * psiFn x := by
        have hif : IntervalIntegrable f volume 0 1 := hcf.intervalIntegrable_of_Icc zero_le_one
        have hig : IntervalIntegrable g volume 0 1 := hcg.intervalIntegrable_of_Icc zero_le_one
        have hih : IntervalIntegrable h volume 0 1 := hch.intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_add (hih.sub (hig.const_mul _)) (hif.const_mul _),
          intervalIntegral.integral_sub hih (hig.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rfl
      rw [hlin] at hquad_nn
      have hmul : 0 ≤ ((∫ s in (0 : ℝ)..1, h s) - 2 * t * psiDeriv x + t ^ 2 * psiFn x) * psiFn x :=
        mul_nonneg hquad_nn hpsi_pos.le
      have hsimp : ((∫ s in (0 : ℝ)..1, h s) - 2 * t * psiDeriv x + t ^ 2 * psiFn x) * psiFn x =
          (∫ s in (0 : ℝ)..1, h s) * psiFn x - psiDeriv x ^ 2 := by
        dsimp only [t]; field_simp [hpsi_pos.ne']; ring
      linarith
    have hh_pos : 0 < ∫ s in (0 : ℝ)..1, h s := by
      have hge : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ^ 4 ≤ h s := by
        intro s hs
        have hpos := one_sub_sq_mul_pos hx.2 hs.1 hs.2
        have hle1 : 1 - s ^ 2 * x ≤ 1 := by nlinarith [hx.1, sq_nonneg s]
        have hinv : 1 ≤ ((1 - s ^ 2 * x) ^ 3)⁻¹ :=
          (one_le_inv₀ (pow_pos hpos 3)).mpr (pow_le_one₀ hpos.le hle1)
        dsimp only [h]; nlinarith [pow_nonneg hs.1 4]
      have hs4_int : ∫ s in (0 : ℝ)..1, (s ^ 4 : ℝ) = 1 / 5 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 5 / 5) (s ^ 4) s := fun s _ => by
          convert (hasDerivAt_pow 5 s).div_const (5 : ℝ) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_pow 4).intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
        norm_num
      have hle := intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_pow 4).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hch.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hge
      linarith
    have h2 : psiDeriv2 x = 2 * ∫ s in (0 : ℝ)..1, h s := rfl
    nlinarith
  have hcont : ContinuousOn phiFn (Set.Ico 0 1) := fun x hx =>
    (hderiv_pos x hx).1.continuousAt.continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun x hx => by
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hx
    have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxIoo.1.le, hxIoo.2⟩
    rw [(hderiv_pos x hx').1.deriv]
    exact (hderiv_pos x hx').2

/-- Exact algebraic formula `ψ'(x) = ((1 - x)⁻¹ - ψ(x)) / (2x)` for `x ∈ (0, 1)`. -/
lemma psiDeriv_eq_formula {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    psiDeriv x = ((1 - x)⁻¹ - psiFn x) / (2 * x) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u * (1 - u ^ 2 * x)⁻¹)
        ((1 - s ^ 2 * x)⁻¹ + 2 * x * (s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hpos := one_sub_sq_mul_pos hx1 hs.1 hs.2
    have hlin : HasDerivAt (fun u : ℝ => 1 - u ^ 2 * x) (-(2 * s * x)) s := by
      have h1 := ((hasDerivAt_pow 2 s).mul_const x).const_sub (1 : ℝ)
      convert h1 using 1; ring
    have hmul : HasDerivAt (fun u : ℝ => u * (1 - u ^ 2 * x)⁻¹)
        (1 * (1 - s ^ 2 * x)⁻¹ + s * (-(-(2 * s * x)) / (1 - s ^ 2 * x) ^ 2)) s :=
      (hasDerivAt_id s).mul (hlin.inv hpos.ne')
    convert hmul using 1
    field_simp [hpos.ne']
  have hcont1 : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
      fun s hs => (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'
  have hcont2 : ContinuousOn (fun s : ℝ => s ^ 2 * ((1 - s ^ 2 * x) ^ 2)⁻¹) (Set.Icc 0 1) :=
    (continuousOn_pow 2).mul (ContinuousOn.inv₀
      ((continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)).pow 2)
      fun s hs => pow_ne_zero 2 (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hcont1.add (continuousOn_const.mul hcont2)).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc zero_le_one)
    ((hcont2.intervalIntegrable_of_Icc zero_le_one).const_mul (2 * x)),
    intervalIntegral.integral_const_mul] at hftc
  have h1 : (1 : ℝ) * (1 - 1 ^ 2 * x)⁻¹ - 0 * (1 - 0 ^ 2 * x)⁻¹ = (1 - x)⁻¹ := by ring
  rw [h1] at hftc
  change psiFn x + 2 * x * psiDeriv x = (1 - x)⁻¹ at hftc
  have hsub : 2 * x * psiDeriv x = (1 - x)⁻¹ - psiFn x := by linarith
  rw [eq_div_iff (by linarith : 2 * x ≠ 0)]; linarith

/-- **Lemma 2, Part 2(b)**: `φ(x) ≤ 1 / (3(1 - x))` for all `x ∈ [0, 1)`.
Proved cleanly via Cauchy–Schwarz `ψ(x) ≥ 3 / (3 - x)`. -/
theorem phiFn_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    phiFn x ≤ 1 / (3 * (1 - x)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · -- At `x = 0`, `psiFn 0 = 1` and `psiDeriv 0 = ∫_0^1 s^2 ds = 1/3`.
    have hpd0 : psiDeriv 0 = 1 / 3 := by
      have h1 : (fun s : ℝ => s ^ 2 * ((1 - s ^ 2 * 0) ^ 2)⁻¹) = fun s => s ^ 2 := by
        ext s; simp
      rw [psiDeriv, h1]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := fun s _ => by
        convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_pow 2).intervalIntegrable_of_Icc zero_le_one)]
      norm_num
    simp [phiFn, psiFn_zero, hpd0]
  · -- By Cauchy–Schwarz, `psiFn x * (1 - x / 3) ≥ 1`, i.e. `(3 - x) * psiFn x ≥ 3`.
    have hcs : 3 ≤ (3 - x) * psiFn x := by
      have hcont_f : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) :=
        ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
          fun s hs => (one_sub_sq_mul_pos hx1 hs.1 hs.2).ne'
      have hcont_g : ContinuousOn (fun s : ℝ => 1 - s ^ 2 * x) (Set.Icc 0 1) :=
        continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const)
      have hint_g : ∫ s in (0 : ℝ)..1, (1 - s ^ 2 * x) = (3 - x) / 3 := by
        have hs2 : ∫ s in (0 : ℝ)..1, (s ^ 2 : ℝ) = 1 / 3 := by
          have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := fun s _ => by
            convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_pow 2).intervalIntegrable_of_Icc zero_le_one)]
          norm_num
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (((continuousOn_pow 2).intervalIntegrable_of_Icc zero_le_one).mul_const x),
          intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hs2]
        ring
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 * x)⁻¹ - 2 * (3 / (3 - x)) +
          (3 / (3 - x)) ^ 2 * (1 - s ^ 2 * x)) := by
        refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
        have hpos_s := one_sub_sq_mul_pos hx1 hs.1 hs.2
        have hsq : (1 - s ^ 2 * x)⁻¹ - 2 * (3 / (3 - x)) + (3 / (3 - x)) ^ 2 * (1 - s ^ 2 * x) =
            (1 - (3 / (3 - x)) * (1 - s ^ 2 * x)) ^ 2 * (1 - s ^ 2 * x)⁻¹ := by
          field_simp [hpos_s.ne', (by linarith : 3 - x ≠ 0)]; ring
        rw [hsq]; positivity
      have hlin : ∫ s in (0 : ℝ)..1, ((1 - s ^ 2 * x)⁻¹ - 2 * (3 / (3 - x)) +
          (3 / (3 - x)) ^ 2 * (1 - s ^ 2 * x)) =
          psiFn x - 2 * (3 / (3 - x)) + (3 / (3 - x)) ^ 2 * ((3 - x) / 3) := by
        rw [intervalIntegral.integral_add
            ((hcont_f.intervalIntegrable_of_Icc zero_le_one).sub intervalIntegrable_const)
            ((hcont_g.intervalIntegrable_of_Icc zero_le_one).const_mul _),
          intervalIntegral.integral_sub (hcont_f.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_g]
        simp [psiFn]
      rw [hlin] at hnn
      have h3x : 0 < 3 - x := by linarith
      have hsimp : (psiFn x - 2 * (3 / (3 - x)) + (3 / (3 - x)) ^ 2 * ((3 - x) / 3)) * (3 - x) =
          (3 - x) * psiFn x - 3 := by field_simp [h3x.ne']; ring
      have hmul := mul_nonneg hnn h3x.le
      linarith
    have hpsi_pos : 0 < psiFn x := psiFn_pos hx1
    have h1x : 0 < 1 - x := by linarith
    rw [phiFn, psiDeriv_eq_formula hpos hx1, div_le_div_iff₀ hpsi_pos (by linarith)]
    have hmul : ((1 - x)⁻¹ - psiFn x) / (2 * x) * (3 * (1 - x)) =
        (3 - 3 * (1 - x) * psiFn x) / (2 * x) := by field_simp [h1x.ne', hpos.ne']
    rw [hmul, div_le_iff₀ (by linarith)]
    linarith

/-- **Lemma 2, Part 2(c) (first bound)**: `ψ(x) ≤ (1 - x)^{-1/3}` for all `x ∈ [0, 1)`.
Proved cleanly by showing `x ↦ (1 - x)^{1/3} ψ(x)` is nonincreasing on `[0, 1)` via Part 2(b). -/
theorem psiFn_le_rpow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    psiFn x ≤ (1 - x) ^ (-(1 / 3 : ℝ)) := by
  let F : ℝ → ℝ := fun u => (1 - u) ^ (1 / 3 : ℝ) * psiFn u
  have hF_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt F
        ((1 - u) ^ (-(2 / 3 : ℝ)) * ((1 - u) * psiDeriv u - (1 / 3) * psiFn u)) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun z : ℝ => (1 - z) ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * (1 - u) ^ ((1 / 3 : ℝ) - 1) * (-1)) u := by
      convert (hlin.rpow_const (Or.inl h1u.ne')) using 1; ring
    have hprod := hrpow.mul (psiFn_hasDerivAt hu.2)
    convert hprod using 1
    have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    have hsplit : (1 - u) ^ (1 / 3 : ℝ) = (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u) := by
      rw [← Real.rpow_add_one h1u.ne']; congr 1; norm_num
    rw [hexp, hsplit]; ring
  have hF_anti : AntitoneOn F (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun u hu => (hF_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        have huIoo : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hu
        exact (hF_deriv u ⟨huIoo.1.le, huIoo.2⟩).differentiableAt.differentiableWithinAt)
      fun u hu => ?_
    have huIoo : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hu
    have hu' : u ∈ Set.Ico (0 : ℝ) 1 := ⟨huIoo.1.le, huIoo.2⟩
    rw [(hF_deriv u hu').deriv]
    have h1u : 0 < 1 - u := by linarith [hu'.2]
    have hphi := phiFn_le hu'.1 hu'.2
    have hpsi_pos : 0 < psiFn u := psiFn_pos hu'.2
    rw [phiFn, div_le_div_iff₀ hpsi_pos (by linarith)] at hphi
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h1u.le _) (by linarith)
  have hle : F x ≤ F 0 := hF_anti ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hF0 : F 0 = 1 := by simp [F, psiFn_zero]
  rw [hF0] at hle
  have h1x : 0 < 1 - x := by linarith
  have hinv : (1 - x) ^ (-(1 / 3 : ℝ)) = ((1 - x) ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg h1x.le (1 / 3)
  rw [hinv, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos h1x _)]
  simpa [F, mul_comm] using hle

/-- **Lemma 2, Part 2(c) (second bound)**: `φ(x) ≥ ((1 - x)^{-2/3} - 1) / (2x)` for `x ∈ (0, 1)`. -/
theorem phiFn_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((1 - x) ^ (-(2 / 3 : ℝ)) - 1) / (2 * x) ≤ phiFn x := by
  have h1x : 0 < 1 - x := by linarith
  have hpsi_pos : 0 < psiFn x := psiFn_pos hx1
  have hpsi_le : psiFn x ≤ (1 - x) ^ (-(1 / 3 : ℝ)) := psiFn_le_rpow hx0.le hx1
  rw [phiFn, psiDeriv_eq_formula hx0 hx1]
  have hrew : ((1 - x)⁻¹ - psiFn x) / (2 * x) / psiFn x =
      (((1 - x) * psiFn x)⁻¹ - 1) / (2 * x) := by
    field_simp [h1x.ne', hpsi_pos.ne', hx0.ne']
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hprod_le : (1 - x) * psiFn x ≤ (1 - x) ^ (2 / 3 : ℝ) := by
    calc (1 - x) * psiFn x ≤ (1 - x) * (1 - x) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpsi_le h1x.le
      _ = (1 - x) ^ (2 / 3 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (1 - x)]
          rw [← Real.rpow_add h1x]; congr 1; norm_num
  have hinv : (1 - x) ^ (-(2 / 3 : ℝ)) ≤ ((1 - x) * psiFn x)⁻¹ := by
    rw [Real.rpow_neg h1x.le (2 / 3)]
    exact inv_anti₀ (mul_pos h1x hpsi_pos) hprod_le
  linarith

/-- **Lemma 2, Part 2(c) (logarithmic mean bound)**:
`L(x, y) ≥ (x y)^{1/3} ((x + y) / 2)^{1/3}` for all `x, y > 0`. -/
theorem logMean_ge_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ (1 / 3 : ℝ) * ((x + y) / 2) ^ (1 / 3 : ℝ) ≤ logMean x y := by
  rw [logMean_eq_div_psiFn hx hy]
  set c2 : ℝ := ((x - y) / (x + y)) ^ 2 with hc2_def
  have hc2_nn : 0 ≤ c2 := sq_nonneg _
  have hc2_lt : c2 < 1 := by
    rw [hc2_def, div_pow, div_lt_one (sq_pos_of_pos (by linarith))]
    nlinarith
  have h1c2 : 1 - c2 = 4 * x * y / (x + y) ^ 2 := by
    rw [hc2_def]; field_simp [(by linarith : x + y ≠ 0)]; ring
  have hpsi_le := psiFn_le_rpow hc2_nn hc2_lt
  have hpsi_pos := psiFn_pos hc2_lt
  have hinv : (1 - c2) ^ (1 / 3 : ℝ) ≤ (psiFn c2)⁻¹ := by
    have h1 : (1 - c2) ^ (-(1 / 3 : ℝ)) = ((1 - c2) ^ (1 / 3 : ℝ))⁻¹ :=
      Real.rpow_neg (by linarith) (1 / 3)
    rw [h1] at hpsi_le
    have hmul : psiFn c2 * (1 - c2) ^ (1 / 3 : ℝ) ≤ 1 := by
      have h1c2_pos : 0 < 1 - c2 := by linarith
      have := mul_le_mul_of_nonneg_right hpsi_le (Real.rpow_nonneg h1c2_pos.le (1 / 3 : ℝ))
      rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos h1c2_pos (1 / 3 : ℝ)).ne'] at this
    rw [← one_div, le_div_iff₀ hpsi_pos]; linarith
  have hge : ((x + y) / 2) * (1 - c2) ^ (1 / 3 : ℝ) ≤ (x + y) / (2 * psiFn c2) := by
    calc ((x + y) / 2) * (1 - c2) ^ (1 / 3 : ℝ)
        ≤ ((x + y) / 2) * (psiFn c2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by linarith)
      _ = (x + y) / (2 * psiFn c2) := by ring
  refine le_trans ?_ hge
  have hxy_pos : 0 < x * y := mul_pos hx hy
  have havg_pos : 0 < (x + y) / 2 := by linarith
  have hrat : 1 - c2 = (x * y) / ((x + y) / 2) ^ 2 := by
    rw [h1c2]; field_simp [(by linarith : x + y ≠ 0)]; ring
  rw [hrat, Real.div_rpow hxy_pos.le (sq_nonneg _)]
  have hsq_pow : (((x + y) / 2) ^ 2) ^ (1 / 3 : ℝ) = ((x + y) / 2) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((x + y) / 2) 2, ← Real.rpow_mul havg_pos.le]; congr 1; norm_num
  rw [hsq_pow]
  have hpow_mul : ((x + y) / 2) / ((x + y) / 2) ^ (2 / 3 : ℝ) = ((x + y) / 2) ^ (1 / 3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ((x + y) / 2)]
    rw [← Real.rpow_sub havg_pos]; congr 1; norm_num
  exact le_of_eq (calc (x * y) ^ (1 / 3 : ℝ) * ((x + y) / 2) ^ (1 / 3 : ℝ)
      = (x * y) ^ (1 / 3 : ℝ) * (((x + y) / 2) / ((x + y) / 2) ^ (2 / 3 : ℝ)) := by rw [hpow_mul]
    _ = ((x + y) / 2) * ((x * y) ^ (1 / 3 : ℝ) / ((x + y) / 2) ^ (2 / 3 : ℝ)) := by ring)

/-! ### Section 2: Depolarizing Channel, Complementary Channel, and Closed-Form BKM (Lemma 2, Part 1) -/

/-- Standard qubit Pauli matrices `I, X, Y, Z`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- Standard depolarizing channel parameters `a, b, η, s`. -/
def depolA (p : ℝ) : ℝ := 1 - p
def depolB (p : ℝ) : ℝ := p / 3
def depolEta (p : ℝ) : ℝ := 1 - 4 * p / 3
def depolS (p : ℝ) : ℝ := 1 - 2 * p / 3

/-- Spectral gap `Δ = √(η^2 + 4 a b r^2)` and eigenvalues `λ_±` of the `{0,3}` block `M₁`. -/
def depolDelta (p r : ℝ) : ℝ := Real.sqrt (depolEta p ^ 2 + 4 * depolA p * depolB p * r ^ 2)
def depolLamP (p r : ℝ) : ℝ := (depolA p + depolB p + depolDelta p r) / 2
def depolLamM (p r : ℝ) : ℝ := (depolA p + depolB p - depolDelta p r) / 2

/-- Axial qubit state `σ(r) = (1/2)(I + r Z)`. -/
def blochStateZ (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + r) / 2 : ℝ) : ℂ), 0; 0, (((1 - r) / 2 : ℝ) : ℂ)]

/-- Qubit depolarizing channel `D_p(ρ) = (1 - p)ρ + (p/3)(XρX + YρY + ZρZ)`. -/
def depolApply (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (depolA p : ℂ) • ρ + (depolB p : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- Weights `(a, b, b, b)` of the canonical Stinespring dilation of `D_p`. -/
def depolWeight (p : ℝ) : Fin 4 → ℝ
  | 0 => depolA p
  | 1 => depolB p
  | 2 => depolB p
  | 3 => depolB p

/-- Canonical complementary channel `D_p^c(ρ)` with `(j, k)` entry `√(w_j w_k) Tr(σ_j ρ σ_k)`. -/
def depolCompApply (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j k =>
    ((Real.sqrt (depolWeight p j * depolWeight p k) : ℝ) : ℂ) * (pauliMat j * ρ * pauliMat k).trace

lemma depolApply_blochStateZ (p r : ℝ) :
    depolApply p (blochStateZ r) = blochStateZ (depolEta p * r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, blochStateZ, depolA, depolB, depolEta, pauliX, pauliY, pauliZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma depolApply_pauliZ (p : ℝ) : depolApply p pauliZ = (depolEta p : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, depolA, depolB, depolEta, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma depolApply_pauliX (p : ℝ) : depolApply p pauliX = (depolEta p : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, depolA, depolB, depolEta, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma depolApply_pauliY (p : ℝ) : depolApply p pauliY = (depolEta p : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, depolA, depolB, depolEta, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Helper: if `σ` is strictly positive and `R` satisfies `(σ + t • 1) * R = 1`, then `posResolvent σ t = R`. -/
lemma posResolvent_eq_of_mul_right {I : Type*} [Fintype I] [DecidableEq I]
    {σ R : Matrix I I ℂ} (hσ : IsStrictlyPos σ) {t : ℝ} (ht : 0 ≤ t)
    (hR : (σ + (t : ℂ) • 1) * R = 1) : posResolvent σ t = R := by
  calc posResolvent σ t
      = posResolvent σ t * 1 := (Matrix.mul_one _).symm
    _ = posResolvent σ t * ((σ + (t : ℂ) • 1) * R) := by rw [hR]
    _ = (posResolvent σ t * (σ + (t : ℂ) • 1)) * R := by rw [← Matrix.mul_assoc]
    _ = R := by rw [posResolvent_mul_left hσ ht, Matrix.one_mul]

/-- Strict positivity of diagonal `2 × 2` real matrix with positive entries. -/
lemma isStrictlyPos_diag2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IsStrictlyPos (!![(u : ℂ), 0; 0, (v : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hH : (!![(u : ℂ), 0; 0, (v : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hquad : ∀ w : Fin 2 → ℂ, (star w ⬝ᵥ (!![(u : ℂ), 0; 0, (v : ℂ)]).mulVec w).re =
      u * ‖w 0‖ ^ 2 + v * ‖w 1‖ ^ 2 := fun w => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, zero_add, Complex.add_re]
    have h0 : (star (w 0) * ((u : ℂ) * w 0)).re = u * ‖w 0‖ ^ 2 := by
      have : star (w 0) * ((u : ℂ) * w 0) = (u : ℂ) * (w 0 * (starRingEnd ℂ) (w 0)) := by
        simp [Complex.star_def]; ring
      rw [this, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : (star (w 1) * ((v : ℂ) * w 1)).re = v * ‖w 1‖ ^ 2 := by
      have : star (w 1) * ((v : ℂ) * w 1) = (v : ℂ) * (w 1 * (starRingEnd ℂ) (w 1)) := by
        simp [Complex.star_def]; ring
      rw [this, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h0, h1]
  have hpsd : (!![(u : ℂ), 0; 0, (v : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun w => ?_⟩
    have him : (star w ⬝ᵥ (!![(u : ℂ), 0; 0, (v : ℂ)]).mulVec w).im = 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, zero_add, Complex.add_im]
      have h0 : star (w 0) * ((u : ℂ) * w 0) = ((u * Complex.normSq (w 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.mul_conj (w 0)]; simp [Complex.star_def]; ring
      have h1 : star (w 1) * ((v : ℂ) * w 1) = ((v * Complex.normSq (w 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.mul_conj (w 1)]; simp [Complex.star_def]; ring
      rw [h0, h1]; simp
    rw [Complex.le_def]; exact ⟨by rw [Complex.zero_re, hquad]; positivity, by rw [Complex.zero_im, him]⟩
  refine ⟨hpsd, fun j => ?_⟩
  let w : Fin 2 → ℂ := fun i => (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hw_norm : star w ⬝ᵥ w = 1 := eigenvec_norm_one hH j
  have hsum : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hw_norm
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.one_re] at hre
    have h0 : (star (w 0) * w 0).re = ‖w 0‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : (star (w 1) * w 1).re = ‖w 1‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hq : (star w ⬝ᵥ (!![(u : ℂ), 0; 0, (v : ℂ)]).mulVec w).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  change 0 < hH.eigenvalues j
  rw [← hq, hquad]
  have hm : 0 < min u v := lt_min hu hv
  have h1 := min_le_left u v
  have h2 := min_le_right u v
  nlinarith [sq_nonneg (‖w 0‖), sq_nonneg (‖w 1‖)]

/-- **Lemma 2, Part 1 (`J_B(Z; r)`, Eq. (9))**:
`J_BKM(D_p(Z) ‖ D_p(σ(r))) = 4 η^2 / (1 - η^2 r^2)`. -/
theorem bkm_depol_Z {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ r)) =
      4 * depolEta p ^ 2 / (1 - depolEta p ^ 2 * r ^ 2) := by
  rw [depolApply_pauliZ, depolApply_blochStateZ, bkmMetric_smul_left]
  set u := depolEta p * r
  have hu_abs : |u| < 1 := by
    have hη : |depolEta p| < 1 := by
      rw [depolEta, abs_lt]; constructor <;> linarith
    calc |depolEta p * r| = |depolEta p| * |r| := abs_mul _ _
      _ ≤ |depolEta p| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hr0]; exact hr1.le) (abs_nonneg _)
      _ < 1 := by linarith
  have hup : 0 < (1 + u) / 2 := by linarith [(abs_lt.mp hu_abs).1]
  have hum : 0 < (1 - u) / 2 := by linarith [(abs_lt.mp hu_abs).2]
  have hσ : IsStrictlyPos (blochStateZ u) := isStrictlyPos_diag2 hup hum
  have hZH : pauliZ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hZH hσ]
  have hres : ∀ t : ℝ, 0 ≤ t → posResolvent (blochStateZ u) t =
      !![((((1 + u) / 2 + t)⁻¹ : ℝ) : ℂ), 0; 0, ((((1 - u) / 2 + t)⁻¹ : ℝ) : ℂ)] := fun t ht => by
    refine posResolvent_eq_of_mul_right hσ ht ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochStateZ, Matrix.mul_apply, Fin.sum_univ_two]
    · have h1 : ((1 + (u : ℂ)) / 2 + (t : ℂ)) = (((1 + u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
    · have h2 : ((1 - (u : ℂ)) / 2 + (t : ℂ)) = (((1 - u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (pauliZ * posResolvent (blochStateZ u) t * pauliZ * posResolvent (blochStateZ u) t).trace.re =
        (((1 + u) / 2 + t) * ((1 + u) / 2 + t))⁻¹ + (((1 - u) / 2 + t) * ((1 - u) / 2 + t))⁻¹ := by
    intro t ht
    rw [hres t (Set.mem_Ioi.mp ht).le]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero, Complex.add_re,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi htr,
    MeasureTheory.integral_add (integrableOn_Ioi_inv_mul hup hup) (integrableOn_Ioi_inv_mul hum hum),
    integral_Ioi_inv_mul_eq_inv_logMean hup hup, integral_Ioi_inv_mul_eq_inv_logMean hum hum,
    logMean_self, logMean_self]
  have hu2 : 1 - depolEta p ^ 2 * r ^ 2 = (1 + u) * (1 - u) := by dsimp only [u]; ring
  rw [hu2]
  field_simp [(by linarith : 1 + u ≠ 0), (by linarith : 1 - u ≠ 0)]
  ring

/-- **Lemma 2, Part 1 (`J_B(X; r)`, Eq. (9))**:
`J_BKM(D_p(X) ‖ D_p(σ(r))) = 4 η^2 ψ(η^2 r^2)`. -/
theorem bkm_depol_X {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolApply p pauliX) (depolApply p (blochStateZ r)) =
      4 * depolEta p ^ 2 * psiFn (depolEta p ^ 2 * r ^ 2) := by
  rw [depolApply_pauliX, depolApply_blochStateZ, bkmMetric_smul_left]
  set u := depolEta p * r
  have hu_abs : |u| < 1 := by
    have hη : |depolEta p| < 1 := by rw [depolEta, abs_lt]; constructor <;> linarith
    calc |depolEta p * r| = |depolEta p| * |r| := abs_mul _ _
      _ ≤ |depolEta p| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hr0]; exact hr1.le) (abs_nonneg _)
      _ < 1 := by linarith
  have hup : 0 < (1 + u) / 2 := by linarith [(abs_lt.mp hu_abs).1]
  have hum : 0 < (1 - u) / 2 := by linarith [(abs_lt.mp hu_abs).2]
  have hσ : IsStrictlyPos (blochStateZ u) := isStrictlyPos_diag2 hup hum
  have hXH : pauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hXH hσ]
  have hres : ∀ t : ℝ, 0 ≤ t → posResolvent (blochStateZ u) t =
      !![((((1 + u) / 2 + t)⁻¹ : ℝ) : ℂ), 0; 0, ((((1 - u) / 2 + t)⁻¹ : ℝ) : ℂ)] := fun t ht => by
    refine posResolvent_eq_of_mul_right hσ ht ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochStateZ, Matrix.mul_apply, Fin.sum_univ_two]
    · have h1 : ((1 + (u : ℂ)) / 2 + (t : ℂ)) = (((1 + u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
    · have h2 : ((1 - (u : ℂ)) / 2 + (t : ℂ)) = (((1 - u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (pauliX * posResolvent (blochStateZ u) t * pauliX * posResolvent (blochStateZ u) t).trace.re =
        2 * (((1 + u) / 2 + t) * ((1 - u) / 2 + t))⁻¹ := by
    intro t ht
    rw [hres t (Set.mem_Ioi.mp ht).le]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one, Complex.add_re,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi htr, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_mul_eq_inv_logMean hup hum, logMean_eq_div_psiFn hup hum]
  have hsum : (1 + u) / 2 + (1 - u) / 2 = 1 := by ring
  have hdiff : ((1 + u) / 2 - (1 - u) / 2) / ((1 + u) / 2 + (1 - u) / 2) = u := by ring
  rw [hdiff, hsum]
  have hu2 : u ^ 2 = depolEta p ^ 2 * r ^ 2 := by dsimp only [u]; ring
  rw [hu2]
  field_simp
  ring

/-! ### Complementary Channel Closed-Form Matrices and BKM (Eqs. (10)–(11)) -/

/-- Explicit block-diagonal form of `D_p^c(σ(r))`. -/
lemma depolCompApply_blochStateZ {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolCompApply p (blochStateZ r) =
      !![(depolA p : ℂ), 0, 0, ((Real.sqrt (depolA p * depolB p) * r : ℝ) : ℂ);
         0, (depolB p : ℂ), -Complex.I * ((depolB p * r : ℝ) : ℂ), 0;
         0, Complex.I * ((depolB p * r : ℝ) : ℂ), (depolB p : ℂ), 0;
         ((Real.sqrt (depolA p * depolB p) * r : ℝ) : ℂ), 0, 0, (depolB p : ℂ)] := by
  have ha : 0 ≤ depolA p := by simp [depolA]; linarith
  have hb : 0 ≤ depolB p := by simp [depolB]; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolCompApply, depolWeight, pauliMat, pauliI, pauliX, pauliY, pauliZ, blochStateZ,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sqrt_mul_self ha, Real.sqrt_mul_self hb, mul_comm (depolB p) (depolA p)] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Explicit form of `D_p^c(Z)`. -/
lemma depolCompApply_pauliZ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolCompApply p pauliZ =
      !![0, 0, 0, ((2 * Real.sqrt (depolA p * depolB p) : ℝ) : ℂ);
         0, 0, -Complex.I * ((2 * depolB p : ℝ) : ℂ), 0;
         0, Complex.I * ((2 * depolB p : ℝ) : ℂ), 0, 0;
         ((2 * Real.sqrt (depolA p * depolB p) : ℝ) : ℂ), 0, 0, 0] := by
  have hb : 0 ≤ depolB p := by simp [depolB]; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolCompApply, depolWeight, pauliMat, pauliI, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sqrt_mul_self hb, mul_comm (depolB p) (depolA p)] <;>
    ring

/-- Explicit form of `D_p^c(X)`. -/
lemma depolCompApply_pauliX {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolCompApply p pauliX =
      !![0, ((2 * Real.sqrt (depolA p * depolB p) : ℝ) : ℂ), 0, 0;
         ((2 * Real.sqrt (depolA p * depolB p) : ℝ) : ℂ), 0, 0, 0;
         0, 0, 0, -Complex.I * ((2 * depolB p : ℝ) : ℂ);
         0, 0, Complex.I * ((2 * depolB p : ℝ) : ℂ), 0] := by
  have hb : 0 ≤ depolB p := by simp [depolB]; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolCompApply, depolWeight, pauliMat, pauliI, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sqrt_mul_self hb, mul_comm (depolB p) (depolA p)] <;>
    ring

lemma depolLamP_add_depolLamM (p r : ℝ) : depolLamP p r + depolLamM p r = depolA p + depolB p := by
  simp only [depolLamP, depolLamM]; ring

lemma depolLamP_sub_depolLamM (p r : ℝ) : depolLamP p r - depolLamM p r = depolDelta p r := by
  simp only [depolLamP, depolLamM]; ring

lemma depolDelta_sq {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolDelta p r ^ 2 = depolEta p ^ 2 + 4 * depolA p * depolB p * r ^ 2 := by
  have ha : 0 ≤ depolA p := by simp [depolA]; linarith
  have hb : 0 ≤ depolB p := by simp [depolB]; linarith
  exact Real.sq_sqrt (by positivity)

lemma depolLamP_mul_depolLamM {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolLamP p r * depolLamM p r = depolA p * depolB p * (1 - r ^ 2) := by
  have hsq := depolDelta_sq hp0 hp1 (r := r)
  have h1 : depolLamP p r * depolLamM p r = ((depolA p + depolB p) ^ 2 - depolDelta p r ^ 2) / 4 := by
    simp only [depolLamP, depolLamM]; ring
  rw [h1, hsq]
  simp only [depolA, depolB, depolEta]; ring

lemma depolLamM_pos {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < depolLamM p r := by
  have ha : 0 < depolA p := by simp [depolA]; linarith
  have hb : 0 < depolB p := by simp [depolB]; linarith
  have hprod : 0 < depolLamP p r * depolLamM p r := by
    rw [depolLamP_mul_depolLamM hp0.le hp1.le]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    exact mul_pos (mul_pos ha hb) h1r2
  have hlp : 0 < depolLamP p r := by
    simp only [depolLamP]
    have hΔ : 0 ≤ depolDelta p r := Real.sqrt_nonneg _
    linarith
  exact pos_of_mul_pos_right hprod hlp.le

lemma depolLamP_pos {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < depolLamP p r := by
  have ha : 0 < depolA p := by simp [depolA]; linarith
  have hb : 0 < depolB p := by simp [depolB]; linarith
  have hΔ : 0 ≤ depolDelta p r := Real.sqrt_nonneg _
  simp only [depolLamP]; linarith

/-- Strict positivity of `D_p^c(σ(r))` for `p ∈ (0, 1)` and `r ∈ [0, 1)`. -/
lemma isStrictlyPos_depolComp_blochStateZ {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsStrictlyPos (depolCompApply p (blochStateZ r)) := by
  rw [depolCompApply_blochStateZ hp0.le hp1.le]
  set a := depolA p
  set b := depolB p
  set c := Real.sqrt (a * b)
  have ha : 0 < a := by simp [a, depolA]; linarith
  have hb : 0 < b := by simp [b, depolB]; linarith
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![(a : ℂ), 0, 0, ((c * r : ℝ) : ℂ);
       0, (b : ℂ), -Complex.I * ((b * r : ℝ) : ℂ), 0;
       0, Complex.I * ((b * r : ℝ) : ℂ), (b : ℂ), 0;
       ((c * r : ℝ) : ℂ), 0, 0, (b : ℂ)]
  have hH : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply]
  have hquad_re : ∀ w : Fin 4 → ℂ,
      (star w ⬝ᵥ M.mulVec w).re =
        (a * ‖w 0‖ ^ 2 + 2 * c * r * (star (w 0) * w 3).re + b * ‖w 3‖ ^ 2) +
        b * (‖w 1‖ ^ 2 + 2 * r * (star (w 1) * w 2).im + ‖w 2‖ ^ 2) := fun w => by
    have hnorm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsym_re : ∀ u v : ℂ, (star v * u).re = (star u * v).re := fun u v => by
      have : star v * u = star (star u * v) := by simp [mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    have hsym_im : ∀ u v : ℂ, (star v * u).im = -(star u * v).im := fun u v => by
      have : star v * u = star (star u * v) := by simp [mul_comm]
      rw [this, Complex.star_def, Complex.conj_im]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, M, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add, mul_add]
    have h00 : (star (w 0) * ((a : ℂ) * w 0)).re = a * ‖w 0‖ ^ 2 := by
      have : star (w 0) * ((a : ℂ) * w 0) = (a : ℂ) * (star (w 0) * w 0) := by ring
      rw [this, Complex.re_ofReal_mul, hnorm]
    have h33 : (star (w 3) * ((b : ℂ) * w 3)).re = b * ‖w 3‖ ^ 2 := by
      have : star (w 3) * ((b : ℂ) * w 3) = (b : ℂ) * (star (w 3) * w 3) := by ring
      rw [this, Complex.re_ofReal_mul, hnorm]
    have h11 : (star (w 1) * ((b : ℂ) * w 1)).re = b * ‖w 1‖ ^ 2 := by
      have : star (w 1) * ((b : ℂ) * w 1) = (b : ℂ) * (star (w 1) * w 1) := by ring
      rw [this, Complex.re_ofReal_mul, hnorm]
    have h22 : (star (w 2) * ((b : ℂ) * w 2)).re = b * ‖w 2‖ ^ 2 := by
      have : star (w 2) * ((b : ℂ) * w 2) = (b : ℂ) * (star (w 2) * w 2) := by ring
      rw [this, Complex.re_ofReal_mul, hnorm]
    have h03 : (star (w 0) * (((c * r : ℝ) : ℂ) * w 3)).re = c * r * (star (w 0) * w 3).re := by
      have : star (w 0) * (((c * r : ℝ) : ℂ) * w 3) = ((c * r : ℝ) : ℂ) * (star (w 0) * w 3) := by ring
      rw [this, Complex.re_ofReal_mul]
    have h30 : (star (w 3) * (((c * r : ℝ) : ℂ) * w 0)).re = c * r * (star (w 0) * w 3).re := by
      have : star (w 3) * (((c * r : ℝ) : ℂ) * w 0) = ((c * r : ℝ) : ℂ) * (star (w 3) * w 0) := by ring
      rw [this, Complex.re_ofReal_mul, hsym_re]
    have h12 : (star (w 1) * (-Complex.I * ((b * r : ℝ) : ℂ) * w 2)).re = b * r * (star (w 1) * w 2).im := by
      have : star (w 1) * (-Complex.I * ((b * r : ℝ) : ℂ) * w 2) =
          -((b * r : ℝ) : ℂ) * (Complex.I * (star (w 1) * w 2)) := by ring
      rw [this, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    have h21 : (star (w 2) * (Complex.I * ((b * r : ℝ) : ℂ) * w 1)).re = b * r * (star (w 1) * w 2).im := by
      have : star (w 2) * (Complex.I * ((b * r : ℝ) : ℂ) * w 1) =
          ((b * r : ℝ) : ℂ) * (Complex.I * (star (w 2) * w 1)) := by ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, hsym_im]; ring
    have h12' : (-(star (w 1) * (Complex.I * ((b * r : ℝ) : ℂ) * w 2))).re = b * r * (star (w 1) * w 2).im := by
      rw [← h12]; congr 1; ring
    simp only [Complex.add_re, h00, h33, h11, h22, h03, h30, h12, h21, h12']
    ring
  have hquad_lb : ∀ w : Fin 4 → ℂ,
      (1 - r) * (a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2 + b * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2)) ≤
        (star w ⬝ᵥ M.mulVec w).re := fun w => by
    rw [hquad_re]
    have h03_le : -(‖w 0‖ * ‖w 3‖) ≤ (star (w 0) * w 3).re := by
      have h1 : |(star (w 0) * w 3).re| ≤ ‖star (w 0) * w 3‖ := Complex.abs_re_le_norm _
      rw [norm_mul, norm_star] at h1
      linarith [(abs_le.mp h1).1]
    have h12_le : -(‖w 1‖ * ‖w 2‖) ≤ (star (w 1) * w 2).im := by
      have h1 : |(star (w 1) * w 2).im| ≤ ‖star (w 1) * w 2‖ := Complex.abs_im_le_norm _
      rw [norm_mul, norm_star] at h1
      linarith [(abs_le.mp h1).1]
    have hc_pos : 0 ≤ c := Real.sqrt_nonneg _
    have h03_amgm : 2 * c * (‖w 0‖ * ‖w 3‖) ≤ a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt a * ‖w 0‖ - Real.sqrt b * ‖w 3‖) ^ 2 := sq_nonneg _
      have hcr : Real.sqrt a * Real.sqrt b = c := (Real.sqrt_mul ha.le b).symm
      have hexp : (Real.sqrt a * ‖w 0‖ - Real.sqrt b * ‖w 3‖) ^ 2 =
          a * ‖w 0‖ ^ 2 - 2 * c * (‖w 0‖ * ‖w 3‖) + b * ‖w 3‖ ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
        linear_combination -2 * ‖w 0‖ * ‖w 3‖ * hcr
      linarith
    have h12_amgm : 2 * (‖w 1‖ * ‖w 2‖) ≤ ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w 1‖ - ‖w 2‖)]
    have hA : -r * (a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2) ≤ 2 * c * r * (star (w 0) * w 3).re := by
      have h1 : -(2 * c * r * (‖w 0‖ * ‖w 3‖)) ≤ 2 * c * r * (star (w 0) * w 3).re := by
        have := mul_le_mul_of_nonneg_left h03_le (mul_nonneg (mul_nonneg zero_le_two hc_pos) hr0)
        linarith
      have h2 : 2 * c * r * (‖w 0‖ * ‖w 3‖) ≤ r * (a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h03_amgm hr0
        linarith
      linarith
    have hB : -r * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2) ≤ 2 * r * (star (w 1) * w 2).im := by
      have h1 : -(2 * r * (‖w 1‖ * ‖w 2‖)) ≤ 2 * r * (star (w 1) * w 2).im := by
        have := mul_le_mul_of_nonneg_left h12_le (mul_nonneg zero_le_two hr0)
        linarith
      have h2 : 2 * r * (‖w 1‖ * ‖w 2‖) ≤ r * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h12_amgm hr0
        linarith
      linarith
    have hB' : b * (-r * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2)) ≤ b * (2 * r * (star (w 1) * w 2).im) :=
      mul_le_mul_of_nonneg_left hB hb.le
    linarith
  have hpsd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun w => ?_⟩
    have him : (star w ⬝ᵥ M.mulVec w).im = 0 := by
      have hstar : star (star w ⬝ᵥ M.mulVec w) = star w ⬝ᵥ M.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hMij : star (M j i) = M i j := congrFun (congrFun hH.eq i) j
        simp only [Pi.star_apply, star_star, hMij]; ring
      exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)
    rw [Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, him]⟩
    rw [Complex.zero_re]
    have hpos : 0 ≤ (1 - r) * (a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2 + b * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2)) := by
      positivity
    linarith [hquad_lb w]
  refine ⟨hpsd, fun j => ?_⟩
  let w : Fin 4 → ℂ := fun i => (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) i j
  have hw_norm : star w ⬝ᵥ w = 1 := eigenvec_norm_one hH j
  have hsum : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hw_norm
    simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, Complex.add_re, Complex.one_re] at hre
    have hn : ∀ k, (star (w k) * w k).re = ‖w k‖ ^ 2 := fun k => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [hn] at hre; linarith
  have hq : (star w ⬝ᵥ M.mulVec w).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  change 0 < hH.eigenvalues j
  rw [← hq]
  have hm_pos : 0 < min a b := lt_min ha hb
  have hlb1 : min a b * 1 ≤ a * ‖w 0‖ ^ 2 + b * ‖w 3‖ ^ 2 + b * (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2) := by
    have h1 := min_le_left a b
    have h2 := min_le_right a b
    nlinarith [sq_nonneg (‖w 0‖), sq_nonneg (‖w 1‖), sq_nonneg (‖w 2‖), sq_nonneg (‖w 3‖)]
  have hlb2 : 0 < (1 - r) * (min a b * 1) := mul_pos (by linarith) (by linarith)
  linarith [hquad_lb w, mul_le_mul_of_nonneg_left hlb1 (by linarith : 0 ≤ 1 - r)]

/-- Explicit block-diagonal resolvent `(D_p^c(σ(r)) + t I)⁻¹` for `t ≥ 0`. -/
lemma posResolvent_depolComp_blochStateZ {p r t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : 0 ≤ t) :
    posResolvent (depolCompApply p (blochStateZ r)) t =
      let a := depolA p
      let b := depolB p
      let c := Real.sqrt (a * b)
      let D1 := (depolLamP p r + t) * (depolLamM p r + t)
      let D2 := (b * (1 + r) + t) * (b * (1 - r) + t)
      !![(((b + t) / D1 : ℝ) : ℂ), 0, 0, (((-(c * r)) / D1 : ℝ) : ℂ);
         0, (((b + t) / D2 : ℝ) : ℂ), Complex.I * (((b * r) / D2 : ℝ) : ℂ), 0;
         0, -Complex.I * (((b * r) / D2 : ℝ) : ℂ), (((b + t) / D2 : ℝ) : ℂ), 0;
         (((-(c * r)) / D1 : ℝ) : ℂ), 0, 0, (((a + t) / D1 : ℝ) : ℂ)] := by
  have hσ := isStrictlyPos_depolComp_blochStateZ hp0 hp1 hr0 hr1
  refine posResolvent_eq_of_mul_right hσ ht ?_
  rw [depolCompApply_blochStateZ hp0.le hp1.le]
  set a := depolA p
  set b := depolB p
  set c := Real.sqrt (a * b)
  set D1 := (depolLamP p r + t) * (depolLamM p r + t)
  set D2 := (b * (1 + r) + t) * (b * (1 - r) + t)
  have ha : 0 < a := by simp [a, depolA]; linarith
  have hb : 0 < b := by simp [b, depolB]; linarith
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hD1_eq : (a + t) * (b + t) - c ^ 2 * r ^ 2 = D1 := by
    have hsum := depolLamP_add_depolLamM p r
    have hprod := depolLamP_mul_depolLamM hp0.le hp1.le (r := r)
    dsimp only [D1, a, b] at *
    nlinarith [hc_sq]
  have hD2_eq : (b + t) ^ 2 - (b * r) ^ 2 = D2 := by dsimp only [D2]; ring
  have hD1_ne : D1 ≠ 0 :=
    ne_of_gt (mul_pos (by linarith [depolLamP_pos hp0 hp1 hr0 hr1])
                      (by linarith [depolLamM_pos hp0 hp1 hr0 hr1]))
  have hD2_ne : D2 ≠ 0 := ne_of_gt (mul_pos (by nlinarith) (by nlinarith))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_mul,
      add_zero, zero_add] <;>
    push_cast
  all_goals
    try ring
  -- Remaining 4 diagonal entries = 1
  · have hD1c : (D1 : ℂ) ≠ 0 := by exact_mod_cast hD1_ne
    have hD1eqc : ((a : ℂ) + (t : ℂ)) * ((b : ℂ) + (t : ℂ)) - (c : ℂ) ^ 2 * (r : ℂ) ^ 2 = (D1 : ℂ) := by
      exact_mod_cast hD1_eq
    have hc_def : Real.sqrt (a * b) = c := rfl
    rw [hc_def]; field_simp [hD1c]; linear_combination hD1eqc
  · have hD2c : (D2 : ℂ) ≠ 0 := by exact_mod_cast hD2_ne
    have hD2eqc : ((b : ℂ) + (t : ℂ)) ^ 2 - ((b : ℂ) * (r : ℂ)) ^ 2 = (D2 : ℂ) := by
      exact_mod_cast hD2_eq
    have hD2' : (t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2 ≠ 0 := by
      rw [show (t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2 = (D2 : ℂ) by
        linear_combination hD2eqc]
      exact hD2c
    simp only [Complex.I_sq]
    trans (((t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2) *
      ((t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2)⁻¹)
    · ring
    · exact mul_inv_cancel₀ hD2'
  · have hD2c : (D2 : ℂ) ≠ 0 := by exact_mod_cast hD2_ne
    have hD2eqc : ((b : ℂ) + (t : ℂ)) ^ 2 - ((b : ℂ) * (r : ℂ)) ^ 2 = (D2 : ℂ) := by
      exact_mod_cast hD2_eq
    have hD2' : (t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2 ≠ 0 := by
      rw [show (t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2 = (D2 : ℂ) by
        linear_combination hD2eqc]
      exact hD2c
    simp only [Complex.I_sq]
    trans (((t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2) *
      ((t : ℂ) * (b : ℂ) * 2 + (t : ℂ) ^ 2 + (b : ℂ) ^ 2 - (b : ℂ) ^ 2 * (r : ℂ) ^ 2)⁻¹)
    · ring
    · exact mul_inv_cancel₀ hD2'
  · have hD1c : (D1 : ℂ) ≠ 0 := by exact_mod_cast hD1_ne
    have hD1eqc : ((a : ℂ) + (t : ℂ)) * ((b : ℂ) + (t : ℂ)) - (c : ℂ) ^ 2 * (r : ℂ) ^ 2 = (D1 : ℂ) := by
      exact_mod_cast hD1_eq
    have hc_def : Real.sqrt (a * b) = c := rfl
    rw [hc_def]; field_simp [hD1c]; linear_combination hD1eqc

/-- **Lemma 2, Part 1 (`J_E(Z; r)`, Eq. (10))**:
`J_BKM(D_p^c(Z) ‖ D_p^c(σ(r))) = 8b/(1-r^2) + 16ab(a+b)r^2/(Δ^2(1-r^2)) + 8abη^2/(Δ^2 L(λ_+, λ_-))`. -/
theorem bkm_depolComp_Z {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hΔ : 0 < depolDelta p r) :
    bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ r)) =
      8 * depolB p / (1 - r ^ 2) +
        16 * depolA p * depolB p * (depolA p + depolB p) * r ^ 2 / (depolDelta p r ^ 2 * (1 - r ^ 2)) +
        8 * depolA p * depolB p * depolEta p ^ 2 /
          (depolDelta p r ^ 2 * logMean (depolLamP p r) (depolLamM p r)) := by
  have hσ := isStrictlyPos_depolComp_blochStateZ hp0 hp1 hr0 hr1
  have hZH : (depolCompApply p pauliZ).IsHermitian := by
    rw [depolCompApply_pauliZ hp0.le hp1.le]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hZH hσ]
  set a := depolA p
  set b := depolB p
  set c := Real.sqrt (a * b)
  set lp := depolLamP p r
  set lm := depolLamM p r
  set Δ := depolDelta p r
  have ha : 0 < a := by simp [a, depolA]; linarith
  have hb : 0 < b := by simp [b, depolB]; linarith
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hlp : 0 < lp := depolLamP_pos hp0 hp1 hr0 hr1
  have hlm : 0 < lm := depolLamM_pos hp0 hp1 hr0 hr1
  have hbp : 0 < b * (1 + r) := by nlinarith
  have hbm : 0 < b * (1 - r) := by nlinarith
  have hsum : lp + lm = a + b := depolLamP_add_depolLamM p r
  have hdiff : lp - lm = Δ := depolLamP_sub_depolLamM p r
  have hprod : lp * lm = a * b * (1 - r ^ 2) := depolLamP_mul_depolLamM hp0.le hp1.le
  have hΔsq : Δ ^ 2 = depolEta p ^ 2 + 4 * a * b * r ^ 2 := depolDelta_sq hp0.le hp1.le
  -- Pointwise trace identity via partial fractions
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (depolCompApply p pauliZ * posResolvent (depolCompApply p (blochStateZ r)) t *
        depolCompApply p pauliZ * posResolvent (depolCompApply p (blochStateZ r)) t).trace.re =
      4 * b ^ 2 * (((b * (1 + r) + t) * (b * (1 + r) + t))⁻¹ +
                   ((b * (1 - r) + t) * (b * (1 - r) + t))⁻¹) +
      (16 * a ^ 2 * b ^ 2 * r ^ 2 / Δ ^ 2) *
        (((lp + t) * (lp + t))⁻¹ + ((lm + t) * (lm + t))⁻¹) +
      (8 * a * b * depolEta p ^ 2 / Δ ^ 2) * ((lp + t) * (lm + t))⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [posResolvent_depolComp_blochStateZ hp0 hp1 hr0 hr1 ht0, depolCompApply_pauliZ hp0.le hp1.le]
    set D1 := (lp + t) * (lm + t)
    set D2 := (b * (1 + r) + t) * (b * (1 - r) + t)
    have hD1_eq : (a + t) * (b + t) - c ^ 2 * r ^ 2 = D1 := by
      dsimp only [D1]; nlinarith [hc_sq, hsum, hprod]
    have hD2_eq : (b + t) ^ 2 - (b * r) ^ 2 = D2 := by dsimp only [D2]; ring
    have hD1_ne : D1 ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
    have hD2_ne : D2 ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
    have hstep1 :
        (!![(0 : ℂ), 0, 0, ((2 * c : ℝ) : ℂ);
            0, 0, -Complex.I * ((2 * b : ℝ) : ℂ), 0;
            0, Complex.I * ((2 * b : ℝ) : ℂ), 0, 0;
            ((2 * c : ℝ) : ℂ), 0, 0, 0] *
         !![(((b + t) / D1 : ℝ) : ℂ), 0, 0, (((-(c * r)) / D1 : ℝ) : ℂ);
            0, (((b + t) / D2 : ℝ) : ℂ), Complex.I * (((b * r) / D2 : ℝ) : ℂ), 0;
            0, -Complex.I * (((b * r) / D2 : ℝ) : ℂ), (((b + t) / D2 : ℝ) : ℂ), 0;
            (((-(c * r)) / D1 : ℝ) : ℂ), 0, 0, (((a + t) / D1 : ℝ) : ℂ)] *
         !![(0 : ℂ), 0, 0, ((2 * c : ℝ) : ℂ);
            0, 0, -Complex.I * ((2 * b : ℝ) : ℂ), 0;
            0, Complex.I * ((2 * b : ℝ) : ℂ), 0, 0;
            ((2 * c : ℝ) : ℂ), 0, 0, 0] *
         !![(((b + t) / D1 : ℝ) : ℂ), 0, 0, (((-(c * r)) / D1 : ℝ) : ℂ);
            0, (((b + t) / D2 : ℝ) : ℂ), Complex.I * (((b * r) / D2 : ℝ) : ℂ), 0;
            0, -Complex.I * (((b * r) / D2 : ℝ) : ℂ), (((b + t) / D2 : ℝ) : ℂ), 0;
            (((-(c * r)) / D1 : ℝ) : ℂ), 0, 0, (((a + t) / D1 : ℝ) : ℂ)]).trace.re =
        8 * c ^ 2 * ((a + t) * (b + t) + c ^ 2 * r ^ 2) / D1 ^ 2 +
        8 * b ^ 2 * ((b + t) ^ 2 + (b * r) ^ 2) / D2 ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add]
      rw [← Complex.ofReal_re (8 * c ^ 2 * ((a + t) * (b + t) + c ^ 2 * r ^ 2) / D1 ^ 2 +
        8 * b ^ 2 * ((b + t) ^ 2 + (b * r) ^ 2) / D2 ^ 2)]
      congr 1
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hstep1]
    have hpart2 : 8 * b ^ 2 * ((b + t) ^ 2 + (b * r) ^ 2) / D2 ^ 2 =
        4 * b ^ 2 * (((b * (1 + r) + t) * (b * (1 + r) + t))⁻¹ +
                     ((b * (1 - r) + t) * (b * (1 - r) + t))⁻¹) := by
      have h1 : b * (1 + r) + t ≠ 0 := by linarith
      have h2 : b * (1 - r) + t ≠ 0 := by linarith
      dsimp only [D2]
      field_simp [h1, h2]
      ring
    have hpart1 : 8 * c ^ 2 * ((a + t) * (b + t) + c ^ 2 * r ^ 2) / D1 ^ 2 =
        (16 * a ^ 2 * b ^ 2 * r ^ 2 / Δ ^ 2) *
          (((lp + t) * (lp + t))⁻¹ + ((lm + t) * (lm + t))⁻¹) +
        (8 * a * b * depolEta p ^ 2 / Δ ^ 2) * ((lp + t) * (lm + t))⁻¹ := by
      have h1 : lp + t ≠ 0 := by linarith
      have h2 : lm + t ≠ 0 := by linarith
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
      have hnum : (a + t) * (b + t) + c ^ 2 * r ^ 2 = D1 + 2 * a * b * r ^ 2 := by
        rw [← hD1_eq, hc_sq]; ring
      rw [hnum, hc_sq]
      dsimp only [D1]
      field_simp [h1, h2, hΔ_ne]
      have hsq : (lp - lm) ^ 2 = Δ ^ 2 := by rw [hdiff]
      linear_combination 8 * (lp + t) * (lm + t) * hΔsq - 16 * a * b * r ^ 2 * hsq
    linarith [hpart1, hpart2]
  rw [setIntegral_congr_fun measurableSet_Ioi htr]
  have hi1 : IntegrableOn (fun t : ℝ => ((b * (1 + r) + t) * (b * (1 + r) + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hbp hbp
  have hi2 : IntegrableOn (fun t : ℝ => ((b * (1 - r) + t) * (b * (1 - r) + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hbm hbm
  have hi3 : IntegrableOn (fun t : ℝ => ((lp + t) * (lp + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hlp hlp
  have hi4 : IntegrableOn (fun t : ℝ => ((lm + t) * (lm + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hlm hlm
  have hi5 : IntegrableOn (fun t : ℝ => ((lp + t) * (lm + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hlp hlm
  have h12 : IntegrableOn (fun t : ℝ => 4 * b ^ 2 * (((b * (1 + r) + t) * (b * (1 + r) + t))⁻¹ +
      ((b * (1 - r) + t) * (b * (1 - r) + t))⁻¹)) (Set.Ioi 0) := (hi1.add hi2).const_mul _
  have h34 : IntegrableOn (fun t : ℝ => 16 * a ^ 2 * b ^ 2 * r ^ 2 / Δ ^ 2 *
      (((lp + t) * (lp + t))⁻¹ + ((lm + t) * (lm + t))⁻¹)) (Set.Ioi 0) := (hi3.add hi4).const_mul _
  have h1234 : IntegrableOn (fun t : ℝ =>
      4 * b ^ 2 * (((b * (1 + r) + t) * (b * (1 + r) + t))⁻¹ +
        ((b * (1 - r) + t) * (b * (1 - r) + t))⁻¹) +
      16 * a ^ 2 * b ^ 2 * r ^ 2 / Δ ^ 2 *
        (((lp + t) * (lp + t))⁻¹ + ((lm + t) * (lm + t))⁻¹)) (Set.Ioi 0) := h12.add h34
  have h5' : IntegrableOn (fun t : ℝ => 8 * a * b * depolEta p ^ 2 / Δ ^ 2 *
      ((lp + t) * (lm + t))⁻¹) (Set.Ioi 0) := hi5.const_mul _
  rw [MeasureTheory.integral_add h1234 h5',
      MeasureTheory.integral_add h12 h34,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_add hi3 hi4,
      integral_Ioi_inv_mul_eq_inv_logMean hbp hbp, integral_Ioi_inv_mul_eq_inv_logMean hbm hbm,
      integral_Ioi_inv_mul_eq_inv_logMean hlp hlp, integral_Ioi_inv_mul_eq_inv_logMean hlm hlm,
      integral_Ioi_inv_mul_eq_inv_logMean hlp hlm,
      logMean_self, logMean_self, logMean_self, logMean_self]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
  have hL_ne : logMean lp lm ≠ 0 := ne_of_gt (logMean_pos hlp hlm)
  have hterm1 : 4 * b ^ 2 * ((b * (1 + r))⁻¹ + (b * (1 - r))⁻¹) = 8 * b / (1 - r ^ 2) := by
    field_simp [hb.ne', (by linarith : 1 + r ≠ 0), (by linarith : 1 - r ≠ 0), h1r2]; ring
  have hterm2 : 16 * a ^ 2 * b ^ 2 * r ^ 2 / Δ ^ 2 * (lp⁻¹ + lm⁻¹) =
      16 * a * b * (a + b) * r ^ 2 / (Δ ^ 2 * (1 - r ^ 2)) := by
    have hinv : lp⁻¹ + lm⁻¹ = (a + b) / (a * b * (1 - r ^ 2)) := by
      rw [← hsum, ← hprod]; field_simp [hlp.ne', hlm.ne']; ring
    rw [hinv]
    field_simp [ha.ne', hb.ne', h1r2, hΔ_ne]
  have hterm3 : 8 * a * b * depolEta p ^ 2 / Δ ^ 2 * (logMean lp lm)⁻¹ =
      8 * a * b * depolEta p ^ 2 / (Δ ^ 2 * logMean lp lm) := by
    field_simp [hΔ_ne, hL_ne]
  linarith [hterm1, hterm2, hterm3]

/-- **Lemma 2, Part 1 (`J_E(X; r)`, Eq. (11))**:
`J_BKM(D_p^c(X) ‖ D_p^c(σ(r))) = 8 b ψ(r^2) + 8 a b / L(λ_+, λ_-)`. -/
theorem bkm_depolComp_X {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolCompApply p pauliX) (depolCompApply p (blochStateZ r)) =
      8 * depolB p * psiFn (r ^ 2) +
        8 * depolA p * depolB p / logMean (depolLamP p r) (depolLamM p r) := by
  have hσ := isStrictlyPos_depolComp_blochStateZ hp0 hp1 hr0 hr1
  have hXH : (depolCompApply p pauliX).IsHermitian := by
    rw [depolCompApply_pauliX hp0.le hp1.le]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hXH hσ]
  set a := depolA p
  set b := depolB p
  set c := Real.sqrt (a * b)
  set lp := depolLamP p r
  set lm := depolLamM p r
  have ha : 0 < a := by simp [a, depolA]; linarith
  have hb : 0 < b := by simp [b, depolB]; linarith
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hlp : 0 < lp := depolLamP_pos hp0 hp1 hr0 hr1
  have hlm : 0 < lm := depolLamM_pos hp0 hp1 hr0 hr1
  have hbp : 0 < b * (1 + r) := by nlinarith
  have hbm : 0 < b * (1 - r) := by nlinarith
  have hsum : lp + lm = a + b := depolLamP_add_depolLamM p r
  have hprod : lp * lm = a * b * (1 - r ^ 2) := depolLamP_mul_depolLamM hp0.le hp1.le
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (depolCompApply p pauliX * posResolvent (depolCompApply p (blochStateZ r)) t *
        depolCompApply p pauliX * posResolvent (depolCompApply p (blochStateZ r)) t).trace.re =
      8 * b ^ 2 * ((b * (1 + r) + t) * (b * (1 - r) + t))⁻¹ +
      8 * a * b * ((lp + t) * (lm + t))⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [posResolvent_depolComp_blochStateZ hp0 hp1 hr0 hr1 ht0, depolCompApply_pauliX hp0.le hp1.le]
    set D1 := (lp + t) * (lm + t)
    set D2 := (b * (1 + r) + t) * (b * (1 - r) + t)
    have hD1_eq : (a + t) * (b + t) - c ^ 2 * r ^ 2 = D1 := by
      dsimp only [D1]; nlinarith [hc_sq, hsum, hprod]
    have hD2_eq : (b + t) ^ 2 - (b * r) ^ 2 = D2 := by dsimp only [D2]; ring
    have hD1_ne : D1 ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
    have hD2_ne : D2 ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
    have hstep1 :
        (!![(0 : ℂ), ((2 * c : ℝ) : ℂ), 0, 0;
            ((2 * c : ℝ) : ℂ), 0, 0, 0;
            0, 0, 0, -Complex.I * ((2 * b : ℝ) : ℂ);
            0, 0, Complex.I * ((2 * b : ℝ) : ℂ), 0] *
         !![(((b + t) / D1 : ℝ) : ℂ), 0, 0, (((-(c * r)) / D1 : ℝ) : ℂ);
            0, (((b + t) / D2 : ℝ) : ℂ), Complex.I * (((b * r) / D2 : ℝ) : ℂ), 0;
            0, -Complex.I * (((b * r) / D2 : ℝ) : ℂ), (((b + t) / D2 : ℝ) : ℂ), 0;
            (((-(c * r)) / D1 : ℝ) : ℂ), 0, 0, (((a + t) / D1 : ℝ) : ℂ)] *
         !![(0 : ℂ), ((2 * c : ℝ) : ℂ), 0, 0;
            ((2 * c : ℝ) : ℂ), 0, 0, 0;
            0, 0, 0, -Complex.I * ((2 * b : ℝ) : ℂ);
            0, 0, Complex.I * ((2 * b : ℝ) : ℂ), 0] *
         !![(((b + t) / D1 : ℝ) : ℂ), 0, 0, (((-(c * r)) / D1 : ℝ) : ℂ);
            0, (((b + t) / D2 : ℝ) : ℂ), Complex.I * (((b * r) / D2 : ℝ) : ℂ), 0;
            0, -Complex.I * (((b * r) / D2 : ℝ) : ℂ), (((b + t) / D2 : ℝ) : ℂ), 0;
            (((-(c * r)) / D1 : ℝ) : ℂ), 0, 0, (((a + t) / D1 : ℝ) : ℂ)]).trace.re =
        8 * (c ^ 2 * (b + t) ^ 2 - 2 * c ^ 2 * b ^ 2 * r ^ 2 + b ^ 2 * (a + t) * (b + t)) / (D1 * D2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add]
      rw [← Complex.ofReal_re (8 * (c ^ 2 * (b + t) ^ 2 - 2 * c ^ 2 * b ^ 2 * r ^ 2 + b ^ 2 * (a + t) * (b + t)) / (D1 * D2))]
      congr 1
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hstep1]
    have hsplit : c ^ 2 * (b + t) ^ 2 - 2 * c ^ 2 * b ^ 2 * r ^ 2 + b ^ 2 * (a + t) * (b + t) =
        b ^ 2 * D1 + a * b * D2 := by
      rw [← hD1_eq, ← hD2_eq, hc_sq]; ring
    rw [hsplit]
    field_simp [hD1_ne, hD2_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi htr]
  have hi1 : IntegrableOn (fun t : ℝ => ((b * (1 + r) + t) * (b * (1 - r) + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hbp hbm
  have hi2 : IntegrableOn (fun t : ℝ => ((lp + t) * (lm + t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_inv_mul hlp hlm
  rw [MeasureTheory.integral_add (hi1.const_mul _) (hi2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_inv_mul_eq_inv_logMean hbp hbm, integral_Ioi_inv_mul_eq_inv_logMean hlp hlm,
      logMean_eq_div_psiFn hbp hbm]
  have hsum2 : b * (1 + r) + b * (1 - r) = 2 * b := by ring
  have hdiff2 : (b * (1 + r) - b * (1 - r)) / (b * (1 + r) + b * (1 - r)) = r := by
    field_simp [hb.ne']; ring
  rw [hdiff2, hsum2]
  field_simp [hb.ne']

/-- **Lemma 2, special point `(p, r) = (3/4, 0)`**:
At `p = 3/4, r = 0`, `D_{3/4}^c(I/2) = I_4 / 4`, giving `J_E(Z; 0) = J_E(X; 0) = 4`. -/
theorem bkm_depolComp_three_quarters :
    bkmMetric (depolCompApply (3 / 4) pauliZ) (depolCompApply (3 / 4) (blochStateZ 0)) = 4 ∧
    bkmMetric (depolCompApply (3 / 4) pauliX) (depolCompApply (3 / 4) (blochStateZ 0)) = 4 := by
  have hX : bkmMetric (depolCompApply (3 / 4) pauliX) (depolCompApply (3 / 4) (blochStateZ 0)) = 4 := by
    rw [bkm_depolComp_X (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlam : depolLamP (3 / 4) 0 = 1 / 4 ∧ depolLamM (3 / 4) 0 = 1 / 4 := by
      simp only [depolLamP, depolLamM, depolDelta, depolA, depolB, depolEta]
      norm_num
    rw [hlam.1, hlam.2, logMean_self, zero_pow two_ne_zero, psiFn_zero]
    simp only [depolA, depolB]; norm_num
  refine ⟨?_, hX⟩
  have hσ := isStrictlyPos_depolComp_blochStateZ (p := 3 / 4) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZH : (depolCompApply (3 / 4) pauliZ).IsHermitian := by
    rw [depolCompApply_pauliZ (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hZH hσ]
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (depolCompApply (3 / 4) pauliZ * posResolvent (depolCompApply (3 / 4) (blochStateZ 0)) t *
        depolCompApply (3 / 4) pauliZ * posResolvent (depolCompApply (3 / 4) (blochStateZ 0)) t).trace.re =
      1 * ((1 / 4 + t) * (1 / 4 + t))⁻¹ := by
    intro t ht
    rw [posResolvent_depolComp_blochStateZ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Set.mem_Ioi.mp ht).le, depolCompApply_pauliZ (by norm_num) (by norm_num)]
    have hlp : depolLamP (3 / 4) 0 = 1 / 4 := by simp [depolLamP, depolDelta, depolA, depolB, depolEta]; norm_num
    have hlm : depolLamM (3 / 4) 0 = 1 / 4 := by simp [depolLamM, depolDelta, depolA, depolB, depolEta]; norm_num
    have ha : depolA (3 / 4) = 1 / 4 := by simp [depolA]; norm_num
    have hb : depolB (3 / 4) = 1 / 4 := by simp [depolB]; norm_num
    have hsq14 : Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) = 1 / 4 := by
      rw [Real.sqrt_mul_self (by norm_num)]
    simp only [hlp, hlm, ha, hb, hsq14, mul_zero, neg_zero, zero_div, add_zero, sub_zero, mul_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [← Complex.ofReal_re (1 * ((1 / 4 + t) * (1 / 4 + t))⁻¹)]
    congr 1
    have hD_ne : ((1 / 4 : ℂ) + (t : ℂ)) ≠ 0 := by
      have : (1 / 4 : ℂ) + (t : ℂ) = (((1 / 4 + t : ℝ) : ℂ)) := by push_cast; ring
      rw [this]; exact_mod_cast (by linarith [Set.mem_Ioi.mp ht] : (1 / 4 : ℝ) + t ≠ 0)
    push_cast
    field_simp [hD_ne]
    ring_nf; simp [Complex.I_sq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi htr, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_mul_eq_inv_logMean (by norm_num) (by norm_num), logMean_self]
  norm_num

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
