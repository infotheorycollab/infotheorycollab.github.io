import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorSelf
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Effective keyless detection functions `H(s, r)` for total variation and missed detection:
derivatives, unique root `s_* ∈ (0, s_0)`, second-order Taylor bounds near `(s_*, a)`,
and linearization of `floorSelf`. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset MeasureTheory
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

/-- Standard normal PDF `φ(x) = (2π)^(-1/2) exp(-x^2 / 2)`. -/
abbrev stdNormalPDF (x : ℝ) : ℝ := gaussianPdf1D 1 x

theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold stdNormalPDF gaussianPdf1D
  simp [one_div]

theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPdf1D_pos (by norm_num) x

theorem stdNormalPDF_le_one (x : ℝ) : stdNormalPDF x ≤ 1 := by
  rw [stdNormalPDF_eq]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith [Real.pi_gt_three]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  simpa using mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one

theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  have he : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdNormalPDF_eq
  rw [he]
  fun_prop

theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have he : stdNormalPDF = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) :=
    funext stdNormalPDF_eq
  rw [he]
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 := (hpow.neg).div_const (2 : ℝ)
    have hd : -(2 * x) / 2 = -x := by ring
    rwa [hd] at h2
  have h3 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hd : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * -x) =
      -x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring
  rwa [hd] at h3

private theorem stdNormalPDF_integrable : Integrable stdNormalPDF volume := by
  have he : stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  rw [he]
  exact ProbabilityTheory.integrable_gaussianPDFReal _ _

theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have he : stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  have hint1 : ∫ x : ℝ, stdNormalPDF x = 1 := by
    rw [he]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := 0) (by norm_num)
  rw [← hint1]
  have hfn : stdNormalCDF = fun t => ∫ x : ℝ, (Set.Iic t).indicator stdNormalPDF x := by
    ext t
    simp only [stdNormalCDF, Set.indicator, Set.mem_Iic]
  rw [hfn]
  refine tendsto_integral_filter_of_dominated_convergence stdNormalPDF ?_ ?_ stdNormalPDF_integrable ?_
  · exact Eventually.of_forall fun t =>
      (stdNormalPDF_integrable.indicator measurableSet_Iic).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Set.Iic t
      · simp [hx, abs_of_pos (stdNormalPDF_pos x)]
      · simp [hx, (stdNormalPDF_pos x).le]
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with t ht
    simp [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]

theorem stdNormalCDF_sub_eq_Ioc {a b : ℝ} (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a = ∫ x in Set.Ioc a b, stdNormalPDF x := by
  change (∫ x, (Set.Iic b).indicator stdNormalPDF x) -
    (∫ x, (Set.Iic a).indicator stdNormalPDF x) = _
  rw [← integral_sub (stdNormalPDF_integrable.indicator measurableSet_Iic)
    (stdNormalPDF_integrable.indicator measurableSet_Iic), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases ha : x ≤ a
  · have hb := ha.trans hab
    simp [ha, hb, not_lt_of_ge ha]
  · by_cases hb : x ≤ b
    · simp [ha, hb, lt_of_not_ge ha]
    · simp [ha, hb]

theorem stdNormalCDF_sub_eq_intervalIntegral (a b : ℝ) :
    stdNormalCDF b - stdNormalCDF a = ∫ x in a..b, stdNormalPDF x := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    exact stdNormalCDF_sub_eq_Ioc hab
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]
    have h := stdNormalCDF_sub_eq_Ioc hba
    linarith

theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (continuous_stdNormalPDF.intervalIntegrable 0 x)
    (continuous_stdNormalPDF.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_stdNormalPDF.continuousAt
  have heq : (fun y => ∫ t in (0 : ℝ)..y, stdNormalPDF t) =
      (fun y => stdNormalCDF y - stdNormalCDF 0) :=
    funext fun y => (stdNormalCDF_sub_eq_intervalIntegral 0 y).symm
  rw [heq] at hftc
  simpa using hftc.add_const (stdNormalCDF 0)

theorem stdNormalCDF_lip (x y : ℝ) : |stdNormalCDF x - stdNormalCDF y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h := normalCDF_increment_bounds hxy (K := |x| + |y|)
      (by linarith [neg_abs_le x, abs_nonneg y]) (by linarith [le_abs_self y, abs_nonneg x])
    have hn := (mul_nonneg (gaussianPdf1D_nonneg (by norm_num) (|x| + |y|))
      (sub_nonneg.mpr hxy)).trans h.1
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hn)),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact h.2
  · have h := normalCDF_increment_bounds hyx (K := |x| + |y|)
      (by linarith [neg_abs_le y, abs_nonneg x]) (by linarith [le_abs_self x, abs_nonneg y])
    have hn := (mul_nonneg (gaussianPdf1D_nonneg (by norm_num) (|x| + |y|))
      (sub_nonneg.mpr hyx)).trans h.1
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.2

theorem stdNormalPDF_lip (x y : ℝ) : |stdNormalPDF x - stdNormalPDF y| ≤ |x - y| := by
  have hderiv : ∀ z : ℝ, ‖-z * stdNormalPDF z‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (stdNormalPDF_pos z), stdNormalPDF_eq]
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      linarith [Real.pi_gt_three]
    have h2 : |z| * Real.exp (-z ^ 2 / 2) ≤ 1 := by
      have he : Real.exp (z ^ 2 / 2) ≥ 1 + z ^ 2 / 2 := by
        linarith [Real.add_one_le_exp (z ^ 2 / 2)]
      have hpos : 0 < Real.exp (z ^ 2 / 2) := Real.exp_pos _
      rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one hpos]
      have hsq : |z| ≤ 1 + z ^ 2 / 2 := by
        nlinarith [sq_nonneg (|z| - 1), sq_abs z]
      exact hsq.trans he
    calc
      |z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (|z| * Real.exp (-z ^ 2 / 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := stdNormalPDF) (f' := fun z => -z * stdNormalPDF z) (s := Set.univ)
    (fun z _ => (hasDerivAt_stdNormalPDF z).hasDerivWithinAt)
    (fun z _ => hderiv z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem stdNormalCDF_taylor (x₀ x : ℝ) :
    |stdNormalCDF x - (stdNormalCDF x₀ + stdNormalPDF x₀ * (x - x₀))| ≤ (x - x₀) ^ 2 := by
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope stdNormalCDF stdNormalPDF hlt
      (fun z _ => (hasDerivAt_stdNormalCDF z).continuousAt.continuousWithinAt)
      (fun z _ => hasDerivAt_stdNormalCDF z)
    have heq : stdNormalCDF x₀ - stdNormalCDF x = stdNormalPDF c * (x₀ - x) := by
      have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
      linarith
    have hdiff_eq : stdNormalCDF x - (stdNormalCDF x₀ + stdNormalPDF x₀ * (x - x₀)) =
        (stdNormalPDF c - stdNormalPDF x₀) * (x - x₀) := by linarith
    rw [hdiff_eq, abs_mul]
    have hc' : |c - x₀| ≤ |x - x₀| := by
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]
      linarith [hc.1]
    calc
      |stdNormalPDF c - stdNormalPDF x₀| * |x - x₀|
          ≤ |c - x₀| * |x - x₀| := mul_le_mul_of_nonneg_right (stdNormalPDF_lip c x₀) (abs_nonneg _)
      _ ≤ |x - x₀| * |x - x₀| := mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
      _ = (x - x₀) ^ 2 := by rw [← sq, sq_abs]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope stdNormalCDF stdNormalPDF hgt
      (fun z _ => (hasDerivAt_stdNormalCDF z).continuousAt.continuousWithinAt)
      (fun z _ => hasDerivAt_stdNormalCDF z)
    have heq : stdNormalCDF x - stdNormalCDF x₀ = stdNormalPDF c * (x - x₀) := by
      have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
      linarith
    have hdiff_eq : stdNormalCDF x - (stdNormalCDF x₀ + stdNormalPDF x₀ * (x - x₀)) =
        (stdNormalPDF c - stdNormalPDF x₀) * (x - x₀) := by linarith
    rw [hdiff_eq, abs_mul]
    have hc' : |c - x₀| ≤ |x - x₀| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]
      linarith [hc.2]
    calc
      |stdNormalPDF c - stdNormalPDF x₀| * |x - x₀|
          ≤ |c - x₀| * |x - x₀| := mul_le_mul_of_nonneg_right (stdNormalPDF_lip c x₀) (abs_nonneg _)
      _ ≤ |x - x₀| * |x - x₀| := mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
      _ = (x - x₀) ^ 2 := by rw [← sq, sq_abs]

/-- Linearization of `floorSelf b W x` into `a + c * log x / √x + O((log x)^2 / x)`. -/
theorem floorSelf_expand {W : ℝ} (hW : 0 < W) (b : ℝ) :
    let a := stdNormalCDF (b / √W)
    let c := stdNormalPDF (b / √W) / (2 * √W)
    ∀ {x : ℝ}, 1 ≤ x →
      |floorSelf b W x - (a + c * (Real.log x / √x))| ≤ (Real.log x) ^ 2 / (4 * W * x) := by
  intro a c x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 := stdNormalCDF_taylor (b / √W) ((b + Real.log x / (2 * √x)) / √W)
  have hsub : (b + Real.log x / (2 * √x)) / √W - b / √W = Real.log x / (2 * √W * √x) := by
    field_simp [(Real.sqrt_pos.mpr hW).ne', (Real.sqrt_pos.mpr hx0).ne']
    ring
  rw [hsub] at h1
  have hterm : stdNormalPDF (b / √W) * (Real.log x / (2 * √W * √x)) =
      c * (Real.log x / √x) := by
    unfold c; field_simp [(Real.sqrt_pos.mpr hW).ne', (Real.sqrt_pos.mpr hx0).ne']
  rw [hterm] at h1
  refine h1.trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hW.le, Real.sq_sqrt hx0.le]
  ring

/-- The TV threshold `t(s, r) = s/2 - log(r)/s` for `s > 0`. -/
def floorTVThresh (s r : ℝ) : ℝ := s / 2 - Real.log r / s

/-- The effective detection function `H(s, r)` for TV (`s ≥ 0, r ∈ (0, 1)`). -/
def floorTVH (s r : ℝ) : ℝ :=
  if s = 0 then 1 - r
  else stdNormalCDF (floorTVThresh s r) - r * stdNormalCDF (floorTVThresh s r - s)

/-- The effective detection function `H(s, r)` for MD (`α ∈ (0, 1)`). -/
def floorMDH (α s r : ℝ) : ℝ :=
  1 - α - r * stdNormalCDF (gaussQinv α - s)

/-- Exact Gaussian density identity `r * φ(t - s) = φ(t)` at the TV threshold. -/
theorem floorTV_pdf_eq {s r : ℝ} (hs : s ≠ 0) (hr : 0 < r) :
    r * stdNormalPDF (floorTVThresh s r - s) = stdNormalPDF (floorTVThresh s r) := by
  rw [stdNormalPDF_eq, stdNormalPDF_eq]
  have hsq : -(floorTVThresh s r - s) ^ 2 / 2 =
      -(floorTVThresh s r) ^ 2 / 2 - Real.log r := by
    unfold floorTVThresh
    field_simp [hs]
    ring
  rw [hsq, Real.exp_sub, Real.exp_log hr]
  field_simp [hr.ne']

private theorem hasDerivAt_stdNormalCDF_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u => stdNormalCDF (g u)) (stdNormalPDF (g x) * g') x :=
  HasDerivAt.comp x (hasDerivAt_stdNormalCDF (g x)) hg

theorem hasDerivAt_floorTVH_s {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (fun u => floorTVH u r) (r * stdNormalPDF (floorTVThresh s r - s)) s := by
  have hev : (fun u => floorTVH u r) =ᶠ[𝓝 s]
      (fun u => stdNormalCDF (floorTVThresh u r) - r * stdNormalCDF (floorTVThresh u r - u)) := by
    filter_upwards [eventually_gt_nhds hs] with u hu
    simp [floorTVH, hu.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have ht : HasDerivAt (fun u => floorTVThresh u r) (1 / 2 + Real.log r / s ^ 2) s := by
    unfold floorTVThresh
    have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
    have h2 : HasDerivAt (fun u : ℝ => Real.log r / u) (-(Real.log r) / s ^ 2) s := by
      have := (hasDerivAt_inv hs.ne').const_mul (Real.log r)
      convert this using 1
      · ext u; simp [div_eq_mul_inv]
      · ring
    have hsub := h1.fun_sub h2
    have hd : 1 / 2 - -(Real.log r) / s ^ 2 = 1 / 2 + Real.log r / s ^ 2 := by ring
    rwa [hd] at hsub
  have hA := hasDerivAt_stdNormalCDF_comp ht
  have ht' : HasDerivAt (fun u => floorTVThresh u r - u) ((1 / 2 + Real.log r / s ^ 2) - 1) s :=
    ht.fun_sub (hasDerivAt_id' s)
  have hB := hasDerivAt_stdNormalCDF_comp ht'
  have hsub := hA.fun_sub (hB.const_mul r)
  have hpdf := floorTV_pdf_eq hs.ne' hr
  have hd : stdNormalPDF (floorTVThresh s r) * (1 / 2 + Real.log r / s ^ 2) -
      r * (stdNormalPDF (floorTVThresh s r - s) * ((1 / 2 + Real.log r / s ^ 2) - 1)) =
      r * stdNormalPDF (floorTVThresh s r - s) := by
    rw [← hpdf]; ring
  rwa [hd] at hsub

theorem hasDerivAt_floorTVH_r {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (fun u => floorTVH s u) (-stdNormalCDF (floorTVThresh s r - s)) r := by
  have hfun : (fun u => floorTVH s u) =
      (fun u => stdNormalCDF (floorTVThresh s u) - u * stdNormalCDF (floorTVThresh s u - s)) :=
    funext fun u => by simp [floorTVH, hs.ne']
  rw [hfun]
  have ht : HasDerivAt (fun u => floorTVThresh s u) (-(1 / (r * s))) r := by
    unfold floorTVThresh
    have hlog := (Real.hasDerivAt_log hr.ne').div_const s
    have hsub := (hasDerivAt_const r (s / 2)).fun_sub hlog
    have hd : 0 - r⁻¹ / s = -(1 / (r * s)) := by field_simp [hr.ne', hs.ne']; ring
    rwa [hd] at hsub
  have hA := hasDerivAt_stdNormalCDF_comp ht
  have ht' : HasDerivAt (fun u => floorTVThresh s u - s) (-(1 / (r * s))) r :=
    ht.sub_const s
  have hB := hasDerivAt_stdNormalCDF_comp ht'
  have hprod := (hasDerivAt_id' r).fun_mul hB
  have hsub := hA.fun_sub hprod
  have hpdf := floorTV_pdf_eq hs.ne' hr
  have h1 : stdNormalPDF (floorTVThresh s r) * -(1 / (r * s)) -
      (1 * stdNormalCDF (floorTVThresh s r - s) +
        r * (stdNormalPDF (floorTVThresh s r - s) * -(1 / (r * s)))) =
      -stdNormalCDF (floorTVThresh s r - s) := by
    rw [← hpdf]
    ring
  rwa [h1] at hsub

theorem hasDerivAt_floorMDH_s (α s r : ℝ) :
    HasDerivAt (fun u => floorMDH α u r) (r * stdNormalPDF (gaussQinv α - s)) s := by
  unfold floorMDH
  have h1 : HasDerivAt (fun u => gaussQinv α - u) (-1) s := by
    simpa using (hasDerivAt_const s (gaussQinv α)).fun_sub (hasDerivAt_id' s)
  have h2 := hasDerivAt_stdNormalCDF_comp h1
  have h3 := (hasDerivAt_const s (1 - α)).fun_sub (h2.const_mul r)
  have hd : 0 - r * (stdNormalPDF (gaussQinv α - s) * -1) = r * stdNormalPDF (gaussQinv α - s) := by ring
  rwa [hd] at h3

theorem hasDerivAt_floorMDH_r (α s r : ℝ) :
    HasDerivAt (fun u => floorMDH α s u) (-stdNormalCDF (gaussQinv α - s)) r := by
  unfold floorMDH
  have h1 := (hasDerivAt_id' r).mul_const (stdNormalCDF (gaussQinv α - s))
  have h2 := (hasDerivAt_const r (1 - α)).fun_sub h1
  have hd : 0 - 1 * stdNormalCDF (gaussQinv α - s) = -stdNormalCDF (gaussQinv α - s) := by ring
  rwa [hd] at h2

theorem floorTVH_tendsto_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun s => floorTVH s r) (𝓝[>] 0) (𝓝 (1 - r)) := by
  have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
  have hpos : 0 < -Real.log r := neg_pos.mpr hlog
  have hinv : Tendsto (fun s : ℝ => (-Real.log r) / s) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
  have ht1 : Tendsto (fun s => floorTVThresh s r) (𝓝[>] 0) atTop := by
    have heq : (fun s => floorTVThresh s r) = (fun s => (-Real.log r) / s + s / 2) := by
      ext s; unfold floorTVThresh; ring
    rw [heq]
    have h0 : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun s : ℝ => s / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        ((continuous_id.div_const (2 : ℝ)).continuousAt).tendsto
      rw [zero_div] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.atTop_add hinv h0
  have ht2 : Tendsto (fun s => floorTVThresh s r - s) (𝓝[>] 0) atTop := by
    have heq : (fun s => floorTVThresh s r - s) = (fun s => (-Real.log r) / s + (-s / 2)) := by
      ext s; unfold floorTVThresh; ring
    rw [heq]
    have h0 : Tendsto (fun s : ℝ => -s / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun s : ℝ => -s / 2) (𝓝 0) (𝓝 (-0 / 2)) :=
        ((continuous_id.neg.div_const (2 : ℝ)).continuousAt).tendsto
      rw [neg_zero, zero_div] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.atTop_add hinv h0
  have hcdf1 : Tendsto (fun s => stdNormalCDF (floorTVThresh s r)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_stdNormalCDF_atTop.comp ht1
  have hcdf2 : Tendsto (fun s => stdNormalCDF (floorTVThresh s r - s)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_stdNormalCDF_atTop.comp ht2
  have hlim := hcdf1.sub (hcdf2.const_mul r)
  simp only [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp [floorTVH, hs.ne']

theorem floorTVH_strictMono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (fun s => floorTVH s r) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun s => floorTVH s r) (Set.Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hpos
    · have h : ContinuousWithinAt (fun s => floorTVH s r) (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, show floorTVH 0 r = 1 - r by simp [floorTVH]]
        exact floorTVH_tendsto_zero hr0 hr1
      exact continuousWithinAt_Ioi_iff_Ici.mp h
    · exact ((hasDerivAt_floorTVH_s hpos hr0).continuousAt).continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
  intro s hs
  rw [interior_Ici] at hs
  rw [(hasDerivAt_floorTVH_s hs hr0).deriv]
  exact mul_pos hr0 (stdNormalPDF_pos _)

theorem floorTVH_at_one {s : ℝ} (hs : 0 < s) :
    floorTVH s 1 = 2 * stdNormalCDF (s / 2) - 1 := by
  simp only [floorTVH, hs.ne', ↓reduceIte, floorTVThresh, Real.log_one, zero_div, sub_zero, one_mul]
  have hneg : stdNormalCDF (s / 2 - s) = 1 - stdNormalCDF (s / 2) := by
    rw [show s / 2 - s = -(s / 2) by ring]
    exact normalCDF_neg (s / 2)
  linarith

theorem floorTVH_strictAnti_r {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun r => floorTVH s r) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro r hr
    exact (hasDerivAt_floorTVH_r hs hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(hasDerivAt_floorTVH_r hs hr).deriv]
    exact neg_lt_zero.mpr (multiTesting_range _).1

/-- Unique root `s_* ∈ (0, s_0)` of `floorTVH s_* a = δ` for `1 - a < δ < 1`. -/
theorem floorTVH_unique_root {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ0 : 1 - a < δ) (hδ1 : δ < 1) :
    let s₀ := 2 * gaussQinv ((1 - δ) / 2)
    ∃! s : ℝ, 0 < s ∧ s < s₀ ∧ floorTVH s a = δ := by
  intro s₀
  have hhalf : 0 < (1 - δ) / 2 := by linarith
  have hs₀ : 0 < s₀ := (multiShell_tv_threshold (by linarith : 0 < δ) hδ1).1
  have hcdf : 2 * stdNormalCDF (s₀ / 2) - 1 = δ := by
    have hq : stdNormalCDF (gaussQinv ((1 - δ) / 2)) = 1 - (1 - δ) / 2 :=
      gaussQinv_cdf hhalf (by linarith : (1 - δ) / 2 < 1)
    have heq : s₀ / 2 = gaussQinv ((1 - δ) / 2) := by unfold s₀; ring
    rw [heq]
    linarith [hq]
  have h_at_s0 : δ < floorTVH s₀ a := by
    rw [← hcdf, ← floorTVH_at_one hs₀]
    exact floorTVH_strictAnti_r hs₀ (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr zero_lt_one) ha1
  have hcont : ContinuousOn (fun s => floorTVH s a) (Set.Icc 0 s₀) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · have h : ContinuousWithinAt (fun s => floorTVH s a) (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, show floorTVH 0 a = 1 - a by simp [floorTVH]]
        exact floorTVH_tendsto_zero ha0 ha1
      exact (continuousWithinAt_Ioi_iff_Ici.mp h).mono (fun x hx => hx.1)
    · exact ((hasDerivAt_floorTVH_s hpos ha0).continuousAt).continuousWithinAt
  have hmem : δ ∈ Set.Icc (floorTVH 0 a) (floorTVH s₀ a) := by
    simp only [floorTVH, ↓reduceIte]
    exact ⟨hδ0.le, h_at_s0.le⟩
  obtain ⟨s, hsIcc, hseq⟩ := intermediate_value_Icc hs₀.le hcont hmem
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hsIcc.1 with rfl | hpos
    · simp [floorTVH] at hseq; linarith
    · exact hpos
  have hs_lt : s < s₀ := by
    rcases eq_or_lt_of_le hsIcc.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨s, ⟨hs_pos, hs_lt, hseq⟩, fun s' ⟨hs'0, _, hs'eq⟩ => ?_⟩
  exact (floorTVH_strictMono ha0 ha1).injOn (Set.mem_Ici.mpr hs'0.le) (Set.mem_Ici.mpr hs_pos.le)
    (hs'eq.trans hseq.symm)

theorem floorMDH_strictMono {α r : ℝ} (hr0 : 0 < r) :
    StrictMono (fun s => floorMDH α s r) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(hasDerivAt_floorMDH_s α s r).deriv]
  exact mul_pos hr0 (stdNormalPDF_pos _)

/-- Unique root `s_* ∈ (0, s_0)` of `floorMDH α s_* a = δ` for `(1-α)(1-a) < δ < 1-α`. -/
theorem floorMDH_unique_root {α a δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : (1 - α) * (1 - a) < δ) (hδ1 : δ < 1 - α) :
    let s₀ := gaussQinv α - gaussQinv (α + δ)
    ∃! s : ℝ, 0 < s ∧ s < s₀ ∧ floorMDH α s a = δ := by
  intro s₀
  have hδpos : 0 < δ := lt_trans (mul_pos (sub_pos.mpr hα1) (sub_pos.mpr ha1)) hδ0
  have hs₀ : 0 < s₀ := (multiShell_md_threshold hα0 hδpos hδ1).1
  have h0 : floorMDH α 0 a = (1 - α) * (1 - a) := by
    unfold floorMDH
    have hq : stdNormalCDF (gaussQinv α) = 1 - α := gaussQinv_cdf hα0 hα1
    rw [sub_zero, hq]
    ring
  have h_at_s0 : δ < floorMDH α s₀ a := by
    unfold floorMDH
    have heq : gaussQinv α - s₀ = gaussQinv (α + δ) := by unfold s₀; ring
    have hq : stdNormalCDF (gaussQinv (α + δ)) = 1 - (α + δ) :=
      gaussQinv_cdf (by linarith : 0 < α + δ) (by linarith : α + δ < 1)
    rw [heq, hq]
    have hpos : 0 < 1 - (α + δ) := by linarith
    nlinarith
  have hcont : ContinuousOn (fun s => floorMDH α s a) (Set.Icc 0 s₀) :=
    (fun s _ => (hasDerivAt_floorMDH_s α s a).continuousAt.continuousWithinAt)
  obtain ⟨s, hsIcc, hseq⟩ := intermediate_value_Icc hs₀.le hcont
    ⟨by linarith, h_at_s0.le⟩
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hsIcc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hs_lt : s < s₀ := by
    rcases eq_or_lt_of_le hsIcc.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨s, ⟨hs_pos, hs_lt, hseq⟩, fun s' ⟨_, _, hs'eq⟩ => ?_⟩
  exact (floorMDH_strictMono ha0).injective (hs'eq.trans hseq.symm)

private theorem abs_sub_le_of_mem_Ioo {u v w : ℝ} (h1 : min u v < w) (h2 : w < max u v) :
    |w - v| ≤ |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv] at h1; rw [max_eq_right huv] at h2
    rw [abs_of_neg (sub_neg.mpr h2), abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith
  · rw [min_eq_right hvu] at h1; rw [max_eq_left hvu] at h2
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith

/-- Second-order Taylor bound for `floorTVH` on a compact box around `(s_*, a)`. -/
theorem floorTVH_taylor {s₀ a : ℝ} (hs₀ : 0 < s₀) (ha0 : 0 < a) (ha1 : a < 1) :
    let t₀ := floorTVThresh s₀ a
    let Hs := a * stdNormalPDF (t₀ - s₀)
    let Hr := -stdNormalCDF (t₀ - s₀)
    ∃ ρ > 0, ∃ C > 0, ρ < s₀ / 2 ∧ ρ < a / 2 ∧ ρ < (1 - a) / 2 ∧
      ∀ s r : ℝ, |s - s₀| ≤ ρ → |r - a| ≤ ρ →
        |floorTVH s r - (floorTVH s₀ a + Hs * (s - s₀) + Hr * (r - a))| ≤
          C * ((s - s₀) ^ 2 + (r - a) ^ 2) := by
  intro t₀ Hs Hr
  let ρ := min (s₀ / 4) (min (a / 4) ((1 - a) / 4))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρs : ρ < s₀ / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hρa : ρ < a / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρa1 : ρ < (1 - a) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let smin := s₀ / 2
  let rmin := a / 2
  have hsmin : 0 < smin := by positivity
  have hrmin : 0 < rmin := by positivity
  let L₁ := 1 / 2 + |Real.log a| / smin ^ 2 + 1
  let L₂ := 1 / (rmin * smin)
  let L := max L₁ L₂
  have hL : 0 < L := lt_max_of_lt_left (by unfold L₁; positivity)
  refine ⟨ρ, hρ, 4 * L + 2, by positivity, hρs, hρa, hρa1, fun s r hs hr => ?_⟩
  have hs_lo : smin ≤ s := by unfold smin; linarith [(abs_le.mp hs).1, hρs]
  have hs_pos : 0 < s := hsmin.trans_le hs_lo
  have hr_lo : rmin ≤ r := by unfold rmin; linarith [(abs_le.mp hr).1, hρa]
  have hr_pos : 0 < r := hrmin.trans_le hr_lo
  -- Bound `floorTVH s r - floorTVH s a - Hr * (r - a)` via 1D MVT in r
  have hpart1 : |floorTVH s r - floorTVH s a - Hr * (r - a)| ≤
      L * (|s - s₀| + |r - a|) * |r - a| := by
    rcases eq_or_ne r a with rfl | hne
    · simp
    have hmvt : ∃ ξ, min r a < ξ ∧ ξ < max r a ∧
        floorTVH s r - floorTVH s a = (-stdNormalCDF (floorTVThresh s ξ - s)) * (r - a) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => floorTVH s u)
          (fun u => -stdNormalCDF (floorTVThresh s u - s)) hlt
          (fun u hu => (hasDerivAt_floorTVH_r hs_pos (hr_pos.trans_le hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => hasDerivAt_floorTVH_r hs_pos (hr_pos.trans hu.1))
        refine ⟨ξ, by rw [min_eq_left hlt.le]; exact hξ.1, by rw [max_eq_right hlt.le]; exact hξ.2, ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
        linarith
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => floorTVH s u)
          (fun u => -stdNormalCDF (floorTVThresh s u - s)) hgt
          (fun u hu => (hasDerivAt_floorTVH_r hs_pos (ha0.trans_le hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => hasDerivAt_floorTVH_r hs_pos (ha0.trans hu.1))
        refine ⟨ξ, by rw [min_eq_right hgt.le]; exact hξ.1, by rw [max_eq_left hgt.le]; exact hξ.2, ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hsl
        linarith
    obtain ⟨ξ, hξlo, hξhi, hξeq⟩ := hmvt
    have hξ_lo : rmin ≤ ξ := (le_min hr_lo (by unfold rmin; linarith)).trans hξlo.le
    have hξ_pos : 0 < ξ := hrmin.trans_le hξ_lo
    have hξ_dist : |ξ - a| ≤ |r - a| := abs_sub_le_of_mem_Ioo hξlo hξhi
    have hlog_lip : |Real.log ξ - Real.log a| ≤ (1 / rmin) * |ξ - a| := by
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.log) (f' := fun u => u⁻¹) (s := Set.Ici rmin) (C := rmin⁻¹)
        (fun u hu => (Real.hasDerivAt_log (hrmin.trans_le hu).ne').hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hrmin.trans_le hu))]
          exact inv_anti₀ hrmin hu)
        (convex_Ici rmin) (Set.mem_Ici.mpr (show rmin ≤ a by unfold rmin; linarith))
        (Set.mem_Ici.mpr hξ_lo)
      simpa only [Real.norm_eq_abs, one_div] using hsub
    have harg : |(floorTVThresh s ξ - s) - (t₀ - s₀)| ≤ L * (|s - s₀| + |r - a|) := by
      have hdecomp : (floorTVThresh s ξ - s) - (t₀ - s₀) =
          -(s - s₀) / 2 - (Real.log ξ - Real.log a) / s - Real.log a * (1 / s - 1 / s₀) := by
        unfold t₀ floorTVThresh; field_simp [hs_pos.ne', hs₀.ne']; ring
      rw [hdecomp]
      have hinv : |1 / s - 1 / s₀| ≤ |s - s₀| / smin ^ 2 := by
        rw [show 1 / s - 1 / s₀ = -(s - s₀) / (s * s₀) by field_simp [hs_pos.ne', hs₀.ne']; ring]
        rw [abs_div, abs_neg, abs_of_pos (mul_pos hs_pos hs₀)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith [hs_lo, show smin ≤ s₀ by unfold smin; linarith])
      have h1 : |-(s - s₀) / 2| = |s - s₀| / 2 := by
        rw [abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h2 : |(Real.log ξ - Real.log a) / s| ≤ L₂ * |r - a| := by
        rw [abs_div, abs_of_pos hs_pos]
        calc
          |Real.log ξ - Real.log a| / s ≤ (1 / rmin * |ξ - a|) / smin :=
            div_le_div₀ (by positivity) hlog_lip hsmin hs_lo
          _ = L₂ * |ξ - a| := by unfold L₂; field_simp
          _ ≤ L₂ * |r - a| := mul_le_mul_of_nonneg_left hξ_dist (by unfold L₂; positivity)
      have h3 : |Real.log a * (1 / s - 1 / s₀)| ≤ (|Real.log a| / smin ^ 2) * |s - s₀| := by
        rw [abs_mul]
        calc
          |Real.log a| * |1 / s - 1 / s₀| ≤ |Real.log a| * (|s - s₀| / smin ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
          _ = (|Real.log a| / smin ^ 2) * |s - s₀| := by ring
      have htri : |-(s - s₀) / 2 - (Real.log ξ - Real.log a) / s - Real.log a * (1 / s - 1 / s₀)| ≤
          |-(s - s₀) / 2| + |(Real.log ξ - Real.log a) / s| + |Real.log a * (1 / s - 1 / s₀)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have hL1 : 1 / 2 + |Real.log a| / smin ^ 2 ≤ L :=
        (by unfold L₁; linarith : 1 / 2 + |Real.log a| / smin ^ 2 ≤ L₁).trans (le_max_left _ _)
      have hL2 : L₂ ≤ L := le_max_right _ _
      nlinarith [htri, h1, h2, h3, mul_le_mul_of_nonneg_right hL1 (abs_nonneg (s - s₀)),
        mul_le_mul_of_nonneg_right hL2 (abs_nonneg (r - a))]
    rw [hξeq, show -stdNormalCDF (floorTVThresh s ξ - s) * (r - a) - Hr * (r - a) =
      (stdNormalCDF (t₀ - s₀) - stdNormalCDF (floorTVThresh s ξ - s)) * (r - a) by unfold Hr; ring]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((stdNormalCDF_lip _ _).trans (by rw [abs_sub_comm]; exact harg)) (abs_nonneg _)
  -- Bound `floorTVH s a - floorTVH s₀ a - Hs * (s - s₀)` via 1D MVT in s
  have hpart2 : |floorTVH s a - floorTVH s₀ a - Hs * (s - s₀)| ≤ L * |s - s₀| ^ 2 := by
    rcases eq_or_ne s s₀ with rfl | hne
    · simp
    have hmvt : ∃ η, min s s₀ < η ∧ η < max s s₀ ∧
        floorTVH s a - floorTVH s₀ a = (a * stdNormalPDF (floorTVThresh η a - η)) * (s - s₀) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => floorTVH u a)
          (fun u => a * stdNormalPDF (floorTVThresh u a - u)) hlt
          (fun u hu => (hasDerivAt_floorTVH_s (hs_pos.trans_le hu.1) ha0).continuousAt.continuousWithinAt)
          (fun u hu => hasDerivAt_floorTVH_s (hs_pos.trans hu.1) ha0)
        refine ⟨η, by rw [min_eq_left hlt.le]; exact hη.1, by rw [max_eq_right hlt.le]; exact hη.2, ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
        linarith
      · obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => floorTVH u a)
          (fun u => a * stdNormalPDF (floorTVThresh u a - u)) hgt
          (fun u hu => (hasDerivAt_floorTVH_s (hs₀.trans_le hu.1) ha0).continuousAt.continuousWithinAt)
          (fun u hu => hasDerivAt_floorTVH_s (hs₀.trans hu.1) ha0)
        refine ⟨η, by rw [min_eq_right hgt.le]; exact hη.1, by rw [max_eq_left hgt.le]; exact hη.2, ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hsl
        linarith
    obtain ⟨η, hηlo, hηhi, hηeq⟩ := hmvt
    have hη_lo : smin ≤ η := (le_min hs_lo (by unfold smin; linarith)).trans hηlo.le
    have hη_pos : 0 < η := hsmin.trans_le hη_lo
    have hη_dist : |η - s₀| ≤ |s - s₀| := abs_sub_le_of_mem_Ioo hηlo hηhi
    have harg : |(floorTVThresh η a - η) - (t₀ - s₀)| ≤ L * |s - s₀| := by
      have hdecomp : (floorTVThresh η a - η) - (t₀ - s₀) =
          -(η - s₀) / 2 - Real.log a * (1 / η - 1 / s₀) := by
        unfold t₀ floorTVThresh; field_simp [hη_pos.ne', hs₀.ne']; ring
      rw [hdecomp]
      have hinv : |1 / η - 1 / s₀| ≤ |η - s₀| / smin ^ 2 := by
        rw [show 1 / η - 1 / s₀ = -(η - s₀) / (η * s₀) by field_simp [hη_pos.ne', hs₀.ne']; ring]
        rw [abs_div, abs_neg, abs_of_pos (mul_pos hη_pos hs₀)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith [hη_lo, show smin ≤ s₀ by unfold smin; linarith])
      have h1 : |-(η - s₀) / 2| = |η - s₀| / 2 := by
        rw [abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h2 : |Real.log a * (1 / η - 1 / s₀)| ≤ (|Real.log a| / smin ^ 2) * |η - s₀| := by
        rw [abs_mul]
        calc
          |Real.log a| * |1 / η - 1 / s₀| ≤ |Real.log a| * (|η - s₀| / smin ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
          _ = (|Real.log a| / smin ^ 2) * |η - s₀| := by ring
      have hL1 : 1 / 2 + |Real.log a| / smin ^ 2 ≤ L :=
        (by unfold L₁; linarith : 1 / 2 + |Real.log a| / smin ^ 2 ≤ L₁).trans (le_max_left _ _)
      have htri : |-(η - s₀) / 2 - Real.log a * (1 / η - 1 / s₀)| ≤
          |-(η - s₀) / 2| + |Real.log a * (1 / η - 1 / s₀)| := abs_sub _ _
      calc
        |-(η - s₀) / 2 - Real.log a * (1 / η - 1 / s₀)|
            ≤ |η - s₀| / 2 + (|Real.log a| / smin ^ 2) * |η - s₀| := by linarith
        _ = (1 / 2 + |Real.log a| / smin ^ 2) * |η - s₀| := by ring
        _ ≤ L * |s - s₀| := mul_le_mul hL1 hη_dist (abs_nonneg _) hL.le
    rw [hηeq, show a * stdNormalPDF (floorTVThresh η a - η) * (s - s₀) - Hs * (s - s₀) =
      a * (stdNormalPDF (floorTVThresh η a - η) - stdNormalPDF (t₀ - s₀)) * (s - s₀) by unfold Hs; ring]
    rw [abs_mul, abs_mul, abs_of_pos ha0]
    calc
      a * |stdNormalPDF (floorTVThresh η a - η) - stdNormalPDF (t₀ - s₀)| * |s - s₀|
          ≤ 1 * (L * |s - s₀|) * |s - s₀| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul ha1.le ((stdNormalPDF_lip _ _).trans harg) (abs_nonneg _) zero_le_one
      _ = L * |s - s₀| ^ 2 := by ring
  -- Combine both parts
  have hcomb : floorTVH s r - (floorTVH s₀ a + Hs * (s - s₀) + Hr * (r - a)) =
      (floorTVH s r - floorTVH s a - Hr * (r - a)) +
        (floorTVH s a - floorTVH s₀ a - Hs * (s - s₀)) := by ring
  rw [hcomb]
  have htri := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  have hcross : |s - s₀| * |r - a| ≤ (s - s₀) ^ 2 + (r - a) ^ 2 := by
    nlinarith [sq_nonneg (|s - s₀| - |r - a|), sq_abs (s - s₀), sq_abs (r - a)]
  rw [sq_abs] at htri
  have hr2 : |r - a| * |r - a| = (r - a) ^ 2 := by rw [← sq, sq_abs]
  nlinarith [htri, hcross, hr2, sq_nonneg (s - s₀), sq_nonneg (r - a), hL]

/-- Second-order Taylor bound for `floorMDH` everywhere (globally!). -/
theorem floorMDH_taylor (α s₀ a s r : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let t := gaussQinv α
    let Hs := a * stdNormalPDF (t - s₀)
    let Hr := -stdNormalCDF (t - s₀)
    |floorMDH α s r - (floorMDH α s₀ a + Hs * (s - s₀) + Hr * (r - a))| ≤
      2 * ((s - s₀) ^ 2 + (r - a) ^ 2) := by
  intro t Hs Hr
  have hcomb : floorMDH α s r - (floorMDH α s₀ a + Hs * (s - s₀) + Hr * (r - a)) =
      -(r - a) * (stdNormalCDF (t - s) - stdNormalCDF (t - s₀)) -
        a * (stdNormalCDF (t - s) - (stdNormalCDF (t - s₀) + stdNormalPDF (t - s₀) * ((t - s) - (t - s₀)))) := by
    unfold floorMDH Hs Hr t
    ring
  rw [hcomb]
  have h1 : |-(r - a) * (stdNormalCDF (t - s) - stdNormalCDF (t - s₀))| ≤ |r - a| * |s - s₀| := by
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hl := stdNormalCDF_lip (t - s) (t - s₀)
    rwa [show (t - s) - (t - s₀) = -(s - s₀) by ring, abs_neg] at hl
  have h2 : |a * (stdNormalCDF (t - s) - (stdNormalCDF (t - s₀) +
      stdNormalPDF (t - s₀) * ((t - s) - (t - s₀))))| ≤ (s - s₀) ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha0]
    have ht := stdNormalCDF_taylor (t - s₀) (t - s)
    have hsq : ((t - s) - (t - s₀)) ^ 2 = (s - s₀) ^ 2 := by ring
    rw [hsq] at ht
    exact (mul_le_mul ha1 ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcross : |r - a| * |s - s₀| ≤ (s - s₀) ^ 2 + (r - a) ^ 2 := by
    nlinarith [sq_nonneg (|s - s₀| - |r - a|), sq_abs (s - s₀), sq_abs (r - a)]
  have htri := (abs_sub _ _).trans (add_le_add h1 h2)
  nlinarith [htri, hcross, sq_nonneg (s - s₀), sq_nonneg (r - a)]

end

open Lean in
run_cmd do
  for decl in [``stdNormalPDF_eq, ``stdNormalPDF_pos, ``stdNormalPDF_le_one,
      ``tendsto_stdNormalCDF_atTop, ``hasDerivAt_stdNormalPDF, ``hasDerivAt_stdNormalCDF,
      ``stdNormalCDF_lip, ``stdNormalPDF_lip, ``stdNormalCDF_taylor, ``floorSelf_expand,
      ``floorTV_pdf_eq, ``hasDerivAt_floorTVH_s, ``hasDerivAt_floorTVH_r,
      ``hasDerivAt_floorMDH_s, ``hasDerivAt_floorMDH_r, ``floorTVH_tendsto_zero,
      ``floorTVH_strictMono, ``floorTVH_strictAnti_r, ``floorTVH_unique_root,
      ``floorMDH_strictMono, ``floorMDH_unique_root,
      ``floorTVH_taylor, ``floorMDH_taylor] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
