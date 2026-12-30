import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthAnalyticSeries
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryOptimality
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Joint regularity of the signed Poisson divergence family

At fixed intensities in strictly increasing order, factor out the upper
endpoint likelihood. The two remaining likelihood ratios tend to zero
geometrically on a complex neighborhood. Thus one open neighborhood
supports a single logarithm branch for all counts.
-/

open Filter Metric Set
open scoped ContDiff Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private abbrev ComplexParameters := Fin 6 → ℂ

private theorem complexCoordinate_analyticAt (i : Fin 6) (z : ComplexParameters) :
    AnalyticAt ℂ (fun w : ComplexParameters => w i) z :=
  (ContinuousLinearMap.proj i : ComplexParameters →L[ℂ] ℂ).analyticAt z

private noncomputable def upperRowRatio (u hi : ℂ) (y : ℕ) : ℂ :=
  Complex.exp (hi - u) * (u / hi) ^ y

private noncomputable def ternaryUpperFactor (z : ComplexParameters) (y : ℕ) : ℂ :=
  z 3 + (1 - z 3 - z 4) * upperRowRatio (z 0) (z 2) y +
    z 4 * upperRowRatio (z 1) (z 2) y

private theorem ternaryUpperFactor_analyticAt {z : ComplexParameters} (hz : z 2 ≠ 0)
    (y : ℕ) : AnalyticAt ℂ (fun w => ternaryUpperFactor w y) z := by
  let h := fun i => complexCoordinate_analyticAt i z
  have hratio (i : Fin 6) : AnalyticAt ℂ (fun w => upperRowRatio (w i) (w 2) y) z :=
    ((h 2).sub (h i)).cexp'.mul (((h i).div (h 2) hz).pow y)
  exact ((h 3).add (((analyticAt_const.sub (h 3)).sub (h 4)).mul (hratio 0))).add
    ((h 4).mul (hratio 1))

private theorem ternaryUpperFactor_at_binary_re {lo u hi p v : ℝ}
    (hlo : 0 < lo) (hih : 0 < hi) (hpp : p ≤ 1) (y : ℕ) :
    p ≤ (ternaryUpperFactor ![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)] y).re := by
  have hcast : ternaryUpperFactor ![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)] y =
      ((p + (1 - p) * (Real.exp (hi - lo) * (lo / hi) ^ y) : ℝ) : ℂ) := by
    simp [ternaryUpperFactor, upperRowRatio]
  rw [hcast, Complex.ofReal_re]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpp) (by positivity))

/-- There is a common neighborhood where every count has a positive-real-part
upper-row factor and a uniform upper norm bound. -/
private theorem ternaryUpperFactor_uniform {lo u hi p v : ℝ}
    (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi) (hp : 0 < p) (hpp : p < 1) :
    let z₀ : ComplexParameters := ![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)]
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 z₀,
      z 2 ≠ 0 ∧ ∀ y, p / 2 ≤ (ternaryUpperFactor z y).re ∧ ‖ternaryUpperFactor z y‖ ≤ K := by
  intro z₀
  have hu := hlo.trans hlu
  have hh := hu.trans huh
  have hhC : z₀ 2 ≠ 0 := by simpa [z₀] using (Complex.ofReal_ne_zero.mpr hh.ne')
  let R (i : Fin 6) (z : ComplexParameters) := ‖z i / z 2‖
  let C (i : Fin 6) (z : ComplexParameters) := ‖Complex.exp (z 2 - z i)‖
  have hR (i : Fin 6) : ContinuousAt (R i) z₀ := by
    dsimp only [R]
    fun_prop (disch := exact hhC)
  have hC (i : Fin 6) : ContinuousAt (C i) z₀ := by dsimp only [C]; fun_prop
  let ρ := (1 + u / hi) / 2
  have huhi : u / hi < 1 := (div_lt_one hh).mpr huh
  have hlohi : lo / hi < u / hi := div_lt_div_of_pos_right hlu hh
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ : ρ < 1 := by dsimp [ρ]; linarith only [huhi]
  have hR₀ : R 0 z₀ < ρ := by
    have hr : R 0 z₀ = lo / hi := by
      simp [R, z₀, abs_of_pos hlo, abs_of_pos hh]
    rw [hr]
    dsimp [ρ]
    linarith only [hlohi, huhi]
  have hR₁ : R 1 z₀ < ρ := by
    have hr : R 1 z₀ = u / hi := by
      simp [R, z₀, abs_of_pos hu, abs_of_pos hh]
    rw [hr]
    dsimp [ρ]
    linarith only [huhi]
  let U := 2 + C 0 z₀ + C 1 z₀ + p
  have hU : 0 < U := by dsimp [U, C]; positivity
  have htailLim : Tendsto (fun y : ℕ => 2 * U ^ 2 * ρ ^ y) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ).const_mul (2 * U ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htailLim.eventually (Iio_mem_nhds (by linarith : 0 < p / 4)))
  have nearlyHi : ∀ᶠ z in 𝓝 z₀, z 2 ≠ 0 :=
    (continuous_apply (2 : Fin 6)).continuousAt.eventually
      (isOpen_ne.mem_nhds hhC)
  have nearlyExp₀ : ∀ᶠ z in 𝓝 z₀, C 0 z ≤ U :=
    ((hC 0).eventually (Iio_mem_nhds (by dsimp [U]; linarith [norm_nonneg (Complex.exp (z₀ 2 - z₀ 1))] :
      C 0 z₀ < U))).mono fun _ hz => hz.le
  have nearlyExp₁ : ∀ᶠ z in 𝓝 z₀, C 1 z ≤ U :=
    ((hC 1).eventually (Iio_mem_nhds (by dsimp [U]; linarith [norm_nonneg (Complex.exp (z₀ 2 - z₀ 0))] :
      C 1 z₀ < U))).mono fun _ hz => hz.le
  have nearlyR₀ : ∀ᶠ z in 𝓝 z₀, R 0 z ≤ ρ :=
    ((hR 0).eventually (Iio_mem_nhds hR₀)).mono fun _ hz => hz.le
  have nearlyR₁ : ∀ᶠ z in 𝓝 z₀, R 1 z ≤ ρ :=
    ((hR 1).eventually (Iio_mem_nhds hR₁)).mono fun _ hz => hz.le
  have nearlyP_re : ∀ᶠ z : ComplexParameters in 𝓝 z₀, 3 * p / 4 < (z 3).re := by
    have hc := Complex.continuous_re.continuousAt.comp (continuous_apply (3 : Fin 6)).continuousAt
      (x := z₀)
    exact hc.eventually (Ioi_mem_nhds (by simp [z₀] <;> linarith))
  have nearlyP : ∀ᶠ z : ComplexParameters in 𝓝 z₀, ‖z 3‖ ≤ U := by
    have hc : ContinuousAt (fun z : ComplexParameters => ‖z 3‖) z₀ :=
      (continuous_apply (3 : Fin 6)).continuousAt.norm
    exact (hc.eventually (Iio_mem_nhds (by
      have hw : ‖z₀ 3‖ = p := by simp [z₀, abs_of_pos hp]
      change ‖z₀ 3‖ < U
      rw [hw]
      dsimp [U]
      linarith [norm_nonneg (Complex.exp (z₀ 2 - z₀ 0)), norm_nonneg (Complex.exp (z₀ 2 - z₀ 1))]))).mono
        fun _ hz => hz.le
  have nearlyW : ∀ᶠ z : ComplexParameters in 𝓝 z₀, ‖1 - z 3 - z 4‖ ≤ U := by
    have hc : ContinuousAt (fun z : ComplexParameters => ‖1 - z 3 - z 4‖) z₀ := by fun_prop
    exact (hc.eventually (Iio_mem_nhds (by
      have hw : ‖1 - z₀ 3 - z₀ 4‖ = 1 - p := by
        rw [show (1 - z₀ 3 - z₀ 4 : ℂ) = ((1 - p : ℝ) : ℂ) by simp [z₀]]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hpp)]
      change ‖1 - z₀ 3 - z₀ 4‖ < U
      rw [hw]
      dsimp [U]
      linarith [norm_nonneg (Complex.exp (z₀ 2 - z₀ 0)), norm_nonneg (Complex.exp (z₀ 2 - z₀ 1))]))).mono
        fun _ hz => hz.le
  have nearlyQ : ∀ᶠ z : ComplexParameters in 𝓝 z₀, ‖z 4‖ ≤ U := by
    have hc : ContinuousAt (fun z : ComplexParameters => ‖z 4‖) z₀ :=
      (continuous_apply (4 : Fin 6)).continuousAt.norm
    exact (hc.eventually (Iio_mem_nhds (by simpa [z₀] using hU))).mono fun _ hz => hz.le
  have hsmall : ∀ᶠ z in 𝓝 z₀, ∀ y ∈ Finset.range N, p / 2 ≤ (ternaryUpperFactor z y).re := by
    apply (Finset.range N).eventually_all.mpr
    intro y _
    have hc := Complex.continuous_re.continuousAt.comp (ternaryUpperFactor_analyticAt hhC y).continuousAt
    have hb : p ≤ (ternaryUpperFactor z₀ y).re := ternaryUpperFactor_at_binary_re hlo hh hpp.le y
    exact (hc.eventually (Ioi_mem_nhds ((half_lt_self hp).trans_le hb))).mono fun _ hz => hz.le
  refine ⟨U + 2 * U ^ 2, by positivity, ?_⟩
  filter_upwards [nearlyHi, nearlyExp₀, nearlyExp₁, nearlyR₀, nearlyR₁, nearlyP_re, nearlyP, nearlyW,
    nearlyQ, hsmall] with z zh ze₀ ze₁ zr₀ zr₁ zpre zp zw zq zsmall
  refine ⟨zh, fun y => ?_⟩
  have hratio₀ : ‖upperRowRatio (z 0) (z 2) y‖ ≤ U * ρ ^ y := by
    rw [upperRowRatio, norm_mul, norm_pow]
    exact mul_le_mul ze₀ (pow_le_pow_left₀ (norm_nonneg _) zr₀ y) (by positivity) hU.le
  have hratio₁ : ‖upperRowRatio (z 1) (z 2) y‖ ≤ U * ρ ^ y := by
    rw [upperRowRatio, norm_mul, norm_pow]
    exact mul_le_mul ze₁ (pow_le_pow_left₀ (norm_nonneg _) zr₁ y) (by positivity) hU.le
  have hadd : ‖ternaryUpperFactor z y - z 3‖ ≤ 2 * U ^ 2 * ρ ^ y := by
    have hn₀ := mul_le_mul zw hratio₀ (norm_nonneg _) hU.le
    have hn₁ := mul_le_mul zq hratio₁ (norm_nonneg _) hU.le
    rw [show ternaryUpperFactor z y - z 3 =
      (1 - z 3 - z 4) * upperRowRatio (z 0) (z 2) y + z 4 * upperRowRatio (z 1) (z 2) y by
      unfold ternaryUpperFactor; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith only [hn₀, hn₁]
  constructor
  · by_cases hy : y < N
    · exact zsmall y (Finset.mem_range.mpr hy)
    · have ht : ‖ternaryUpperFactor z y - z 3‖ < p / 4 :=
        hadd.trans_lt (hN y (by omega))
      have hre := (Complex.abs_re_le_norm _).trans_lt ht
      rw [Complex.sub_re] at hre
      linarith only [zpre, (abs_lt.mp hre).1]
  · have hnorm := norm_add_le (ternaryUpperFactor z y - z 3) (z 3)
    rw [sub_add_cancel] at hnorm
    have hpower : ρ ^ y ≤ 1 := pow_le_one₀ hρ₀ hρ.le
    have htop := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 2 * U ^ 2 by positivity)
    linarith only [hnorm, hadd, zp, htop]

private theorem norm_complexLog_le_of_re_ge {w : ℂ} {ε K : ℝ} (hε : 0 < ε)
    (hre : ε ≤ w.re) (hK : ‖w‖ ≤ K) :
    ‖Complex.log w‖ ≤ |Real.log ε| + |Real.log K| + Real.pi := by
  have hn : ε ≤ ‖w‖ := hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hlo := Real.log_le_log hε hn
  have hhi := Real.log_le_log (hε.trans_le hn) hK
  have hL : |Real.log ‖w‖| ≤ |Real.log ε| + |Real.log K| := by
    apply abs_le.mpr
    constructor
    · linarith only [hlo, neg_le_abs (Real.log ε), abs_nonneg (Real.log K)]
    · linarith only [hhi, le_abs_self (Real.log K), abs_nonneg (Real.log ε)]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [Complex.log_re, Complex.log_im]
    linarith only [hL, Complex.abs_arg_le_pi w])

private noncomputable def ternaryCrossTerm (z : ComplexParameters) (y : ℕ) : ℂ :=
  (Complex.exp (-z 5) * z 5 ^ y / (y.factorial : ℂ)) * Complex.log (ternaryUpperFactor z y)

private noncomputable def poissonTernaryDivergenceC (z : ComplexParameters) : ℂ :=
  z 2 - z 5 + z 5 * (Complex.log (z 5) - Complex.log (z 2)) -
    ∑' y, ternaryCrossTerm z y

private theorem poissonTernaryDivergenceC_contDiffAt
    {lo u hi p v : ℝ} (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hp : 0 < p) (hpp : p < 1) (hv : 0 < v) (k : ℕ) :
    ContDiffAt ℂ k poissonTernaryDivergenceC
      (![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)] : ComplexParameters) := by
  let z₀ : ComplexParameters := ![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)]
  change ContDiffAt ℂ k _ z₀
  obtain ⟨K, hK, hpos⟩ := ternaryUpperFactor_uniform (v := v) hlo hlu huh hp hpp
  have hpos : ∀ᶠ z in 𝓝 z₀,
      z 2 ≠ 0 ∧ ∀ y, p / 2 ≤ (ternaryUpperFactor z y).re ∧ ‖ternaryUpperFactor z y‖ ≤ K := hpos
  let W := v + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have htest : ∀ᶠ z : ComplexParameters in 𝓝 z₀, ‖z 5‖ ≤ W := by
    have hc : ContinuousAt (fun z : ComplexParameters => ‖z 5‖) z₀ :=
      (continuous_apply (5 : Fin 6)).continuousAt.norm
    exact (hc.eventually (Iio_mem_nhds (by simp [z₀, W, abs_of_pos hv]))).mono fun _ hz => hz.le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hpos.and htest : {z : ComplexParameters | (z 2 ≠ 0 ∧ ∀ y,
      p / 2 ≤ (ternaryUpperFactor z y).re ∧ ‖ternaryUpperFactor z y‖ ≤ K) ∧ ‖z 5‖ ≤ W} ∈ 𝓝 z₀)
  let L := |Real.log (p / 2)| + |Real.log K| + Real.pi
  let M (y : ℕ) := Real.exp W * L * (W ^ y / (y.factorial : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : Summable M := (Real.summable_pow_div_factorial W).mul_left _
  have hM₀ (y : ℕ) : 0 ≤ M y := by dsimp [M]; positivity
  have hterm (y : ℕ) : AnalyticOnNhd ℂ (fun z => ternaryCrossTerm z y) (ball z₀ r) := by
    intro z hz
    obtain ⟨⟨hz2, hrows⟩, _⟩ := hball hz
    have hlog := (ternaryUpperFactor_analyticAt hz2 y).clog
      (Or.inl ((by linarith : 0 < p / 2).trans_le (hrows y).1))
    unfold ternaryCrossTerm
    have htest := complexCoordinate_analyticAt 5 z
    exact ((htest.neg.cexp'.mul (htest.pow y)).div_const).mul hlog
  have hbound (y : ℕ) (z : ComplexParameters) (hz : z ∈ ball z₀ r) :
      ‖ternaryCrossTerm z y‖ ≤ M y := by
    obtain ⟨⟨_, hrows⟩, hV⟩ := hball hz
    have hlog : ‖Complex.log (ternaryUpperFactor z y)‖ ≤ L :=
      norm_complexLog_le_of_re_ge (by linarith) (hrows y).1 (hrows y).2
    have hre : -(z 5).re ≤ W := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hV)
    have he : ‖Complex.exp (-z 5)‖ ≤ Real.exp W := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr hre
    have htest' : ‖Complex.exp (-z 5) * z 5 ^ y / (y.factorial : ℂ)‖ ≤
        Real.exp W * (W ^ y / (y.factorial : ℝ)) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hV y) (by positivity) (by positivity)
    rw [ternaryCrossTerm, norm_mul]
    calc
      _ ≤ (Real.exp W * (W ^ y / (y.factorial : ℝ))) * L :=
        mul_le_mul htest' hlog (norm_nonneg _) (by positivity)
      _ = M y := by unfold M; ring
  have hseries := contDiffAt_tsum_analytic_of_norm_bound k hr hM hM₀ hterm hbound
  have hvlog : AnalyticAt ℂ (fun z : ComplexParameters => Complex.log (z 5)) z₀ :=
    (complexCoordinate_analyticAt 5 z₀).clog
      (Or.inl (by simpa [z₀] using hv))
  have hh := (hlo.trans hlu).trans huh
  have hhlog : AnalyticAt ℂ (fun z : ComplexParameters => Complex.log (z 2)) z₀ :=
    (complexCoordinate_analyticAt 2 z₀).clog
      (Or.inl (by simpa [z₀] using hh))
  have hpoly : AnalyticAt ℂ (fun z : ComplexParameters =>
      z 2 - z 5 + z 5 * (Complex.log (z 5) - Complex.log (z 2))) z₀ :=
    ((complexCoordinate_analyticAt 2 z₀).sub (complexCoordinate_analyticAt 5 z₀)).add
      ((complexCoordinate_analyticAt 5 z₀).mul (hvlog.sub hhlog))
  exact hpoly.contDiffAt.sub hseries

private noncomputable def realUpperRowRatio (u hi : ℝ) (y : ℕ) : ℝ :=
  Real.exp (hi - u) * (u / hi) ^ y

private noncomputable def realUpperFactor (z : Fin 6 → ℝ) (y : ℕ) : ℝ :=
  z 3 + (1 - z 3 - z 4) * realUpperRowRatio (z 0) (z 2) y +
    z 4 * realUpperRowRatio (z 1) (z 2) y

private theorem ternaryUpperFactor_ofReal (z : Fin 6 → ℝ) (y : ℕ) :
    ternaryUpperFactor (fun i => (z i : ℂ)) y = (realUpperFactor z y : ℂ) := by
  simp [ternaryUpperFactor, upperRowRatio, realUpperFactor, realUpperRowRatio]

private theorem poissonPmf_mul_upperRowRatio {u hi : ℝ} (hhi : 0 < hi) (y : ℕ) :
    poissonPmf hi y * realUpperRowRatio u hi y = poissonPmf u y := by
  unfold poissonPmf realUpperRowRatio
  calc
    _ = ((Real.exp (-hi) * Real.exp (hi - u)) * (hi ^ y * (u / hi) ^ y)) /
        (y.factorial : ℝ) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -hi + (hi - u) = -u by ring, ← mul_pow]
      rw [show hi * (u / hi) = u by field_simp]

/-- The divergence of the testing row, with direct signed-mixture weights
in slots 3 and 4 and total intensities in slots 0, 1, 2, and 5. -/
noncomputable def poissonSignedTernaryDivergence (z : Fin 6 → ℝ) : ℝ :=
  poissonKL (z 5) (fun y => (1 - z 3 - z 4) * poissonPmf (z 0) y +
    z 4 * poissonPmf (z 1) y + z 3 * poissonPmf (z 2) y)

private theorem poissonSignedTernaryDivergence_eq_complex {z : Fin 6 → ℝ} {L : ℝ}
    (hlo : 0 < z 0) (hu : 0 < z 1) (hhi : 0 < z 2) (hv : 0 < z 5)
    (hM : ∀ y, 0 < realUpperFactor z y ∧ |Real.log (realUpperFactor z y)| ≤ L) :
    (poissonSignedTernaryDivergence z : ℂ) = poissonTernaryDivergenceC (fun i => (z i : ℂ)) := by
  let Q (y : ℕ) := (1 - z 3 - z 4) * poissonPmf (z 0) y +
    z 4 * poissonPmf (z 1) y + z 3 * poissonPmf (z 2) y
  let P := poissonPmf (z 5)
  let M := realUpperFactor z
  have hQ (y : ℕ) : poissonPmf (z 2) y * M y = Q y := by
    dsimp [Q, M, realUpperFactor]
    rw [show poissonPmf (z 2) y * (z 3 + (1 - z 3 - z 4) * realUpperRowRatio (z 0) (z 2) y +
        z 4 * realUpperRowRatio (z 1) (z 2) y) =
      (1 - z 3 - z 4) * (poissonPmf (z 2) y * realUpperRowRatio (z 0) (z 2) y) +
        z 4 * (poissonPmf (z 2) y * realUpperRowRatio (z 1) (z 2) y) +
        z 3 * poissonPmf (z 2) y by ring]
    rw [poissonPmf_mul_upperRowRatio hhi, poissonPmf_mul_upperRowRatio hhi]
  have hprobQ : HasSum Q 1 := by
    have h₀ := (poissonPmf_hasSum_one hlo.le).mul_left (1 - z 3 - z 4)
    have h₁ := (poissonPmf_hasSum_one hu.le).mul_left (z 4)
    have h₂ := (poissonPmf_hasSum_one hhi.le).mul_left (z 3)
    convert (h₀.add h₁).add h₂ using 1
    simp
  have hprobP : HasSum P 1 := poissonPmf_hasSum_one hv.le
  have hQlog (y : ℕ) : Real.log (P y) - Real.log (Q y) =
      z 2 - z 5 + (y : ℝ) * (Real.log (z 5) - Real.log (z 2)) - Real.log (M y) := by
    rw [← hQ y, Real.log_mul (poissonPmf_pos hhi y).ne' (hM y).1.ne']
    dsimp [P]
    have hlog (t : ℝ) (ht : 0 < t) : Real.log (poissonPmf t y) =
        -t + (y : ℝ) * Real.log t - Real.log (y.factorial : ℝ) := by
      unfold poissonPmf
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow]
    rw [hlog (z 2) hhi, hlog (z 5) hv]
    ring
  have hcross : Summable (fun y => P y * Real.log (M y)) := by
    apply (hprobP.summable.mul_right L).of_norm_bounded
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hv.le y)]
    exact mul_le_mul_of_nonneg_left (hM y).2 (poissonPmf_nonneg hv.le y)
  have hconstant := hprobP.mul_right (z 2 - z 5)
  have hlinear := (poissonPmf_hasSum_mean hv.le).mul_right (Real.log (z 5) - Real.log (z 2))
  have hKL : poissonSignedTernaryDivergence z =
      z 2 - z 5 + z 5 * (Real.log (z 5) - Real.log (z 2)) - ∑' y, P y * Real.log (M y) := by
    unfold poissonSignedTernaryDivergence poissonKL countableRelativeEntropy
    have hterms : HasSum (fun y => relativeTerm (P y) (Q y))
        (((1 * (z 2 - z 5) + z 5 * (Real.log (z 5) - Real.log (z 2))) -
          ∑' y, P y * Real.log (M y)) - 1 + 1) := by
      refine ((((hconstant.add hlinear).sub hcross.hasSum).sub hprobP).add hprobQ).congr_fun ?_
      intro y
      change relativeTerm (P y) (Q y) =
        P y * (z 2 - z 5) + (P y * (y : ℝ)) * (Real.log (z 5) - Real.log (z 2)) -
        P y * Real.log (M y) - P y + Q y
      rw [relativeTerm, hQlog y]
      ring
    simpa only [sub_add_cancel, one_mul] using hterms.tsum_eq
  have hcrossSum : ((∑' y, P y * Real.log (M y) : ℝ) : ℂ) =
      ∑' y, ternaryCrossTerm (fun i => (z i : ℂ)) y := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext y
    unfold ternaryCrossTerm
    rw [ternaryUpperFactor_ofReal]
    have hLog := Complex.ofReal_log (show 0 ≤ M y from (hM y).1.le)
    push_cast [P, poissonPmf]
    rw [hLog]
  rw [hKL, poissonTernaryDivergenceC, Complex.ofReal_sub, hcrossSum]
  push_cast [Complex.ofReal_log hhi.le, Complex.ofReal_log hv.le]
  rfl


/-- All fixed finite mixed derivatives exist around a binary face with
strictly ordered intensities, including variations of both weights and of
the testing and middle-atom locations. -/
theorem poissonSignedTernaryDivergence_contDiffAt
    {lo u hi p v : ℝ} (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hp : 0 < p) (hpp : p < 1) (hv : 0 < v) (k : ℕ) :
    ContDiffAt ℝ k poissonSignedTernaryDivergence
      (![lo, u, hi, p, 0, v] : Fin 6 → ℝ) := by
  let z₀ : Fin 6 → ℝ := ![lo, u, hi, p, 0, v]
  let φ : (Fin 6 → ℝ) → ComplexParameters := fun z i => z i
  let w₀ : ComplexParameters := ![(lo : ℂ), (u : ℂ), (hi : ℂ), (p : ℂ), 0, (v : ℂ)]
  have hw₀ : φ z₀ = w₀ := by
    ext i
    fin_cases i <;> simp [φ, z₀, w₀]
  have hφ : ContDiffAt ℝ k φ z₀ := by
    apply contDiffAt_pi.mpr
    intro i
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ (by fun_prop)
  have hCc := poissonTernaryDivergenceC_contDiffAt hlo hlu huh hp hpp hv k
  have hC : ContDiffAt ℝ k poissonTernaryDivergenceC (φ z₀) :=
    hw₀.symm ▸ hCc.restrict_scalars ℝ
  have hcomp := Complex.reCLM.contDiff.contDiffAt.comp z₀ (hC.comp z₀ hφ)
  apply hcomp.congr_of_eventuallyEq
  obtain ⟨K, _, hnorm⟩ := ternaryUpperFactor_uniform (v := v) hlo hlu huh hp hpp
  have hw : Tendsto φ (𝓝 z₀) (𝓝 w₀) := by simpa only [hw₀] using hφ.continuousAt.tendsto
  have hnorm : ∀ᶠ z in 𝓝 z₀,
      (φ z) 2 ≠ 0 ∧ ∀ y, p / 2 ≤ (ternaryUpperFactor (φ z) y).re ∧ ‖ternaryUpperFactor (φ z) y‖ ≤ K :=
    hw.eventually hnorm
  have hpos (i : Fin 6) (h : 0 < z₀ i) : ∀ᶠ z : Fin 6 → ℝ in 𝓝 z₀, 0 < z i :=
    (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds h)
  filter_upwards [hnorm, hpos 0 (by simpa [z₀] using hlo), hpos 1 (by simpa [z₀] using hlo.trans hlu),
    hpos 2 (by simpa [z₀] using (hlo.trans hlu).trans huh), hpos 5 (by simpa [z₀] using hv)]
    with z hz hzlo hzu hzhi hzv
  have hM (y : ℕ) : 0 < realUpperFactor z y ∧
      |Real.log (realUpperFactor z y)| ≤ |Real.log (p / 2)| + |Real.log K| + Real.pi := by
    have hre : p / 2 ≤ realUpperFactor z y := by
      simpa [φ, ternaryUpperFactor_ofReal] using (hz.2 y).1
    refine ⟨(half_pos hp).trans_le hre, ?_⟩
    have hnorm' := norm_complexLog_le_of_re_ge (half_pos hp) (hz.2 y).1 (hz.2 y).2
    rw [show ternaryUpperFactor (φ z) y = (realUpperFactor z y : ℂ) from ternaryUpperFactor_ofReal z y,
      ← Complex.ofReal_log ((half_pos hp).trans_le hre).le] at hnorm'
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorm'
  exact congrArg Complex.re (poissonSignedTernaryDivergence_eq_complex hzlo hzu hzhi hzv hM)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonSignedTernaryDivergence_contDiffAt
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
