import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Theorems
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopyP
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeCurvature

/-!
# Theorem 3: the exact source-bias threshold for one-copy convexity
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real Set Filter

variable {p : ℝ}

theorem dampingPopulation_zero (hp1 : p < 1) : dampingPopulation p 0 = 1 - p := by
  unfold dampingPopulation
  rw [sub_zero, Real.sqrt_one, sq, mul_div_assoc, div_self (sub_ne_zero.mpr hp1.ne'), mul_one]

theorem dampingPopulation_mem (hp : 1 / 2 ≤ p) (hp1 : p < 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ 1 - p ^ 2) :
    0 ≤ dampingPopulation p D ∧ dampingPopulation p D ≤ 1 - p := by
  have hr : 0 < 1 - p := by linarith
  have hz1 : Real.sqrt (1 - D) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hD' : p ^ 2 ≤ 1 - D := by linarith
  have hzp : p ≤ Real.sqrt (1 - D) := by
    have := Real.sqrt_le_sqrt hD'
    rwa [Real.sqrt_sq (by linarith)] at this
  unfold dampingPopulation
  refine ⟨div_nonneg (sq_nonneg _) hr.le, ?_⟩
  rw [div_le_iff₀ hr]
  have : (Real.sqrt (1 - D) - p) ^ 2 ≤ (1 - p) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hzp) (by linarith) 2
  nlinarith

theorem binaryEntropy_zero' : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

theorem binaryEntropy_symm (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  rw [binaryEntropy, binaryEntropy, sub_sub_cancel, add_comm]

theorem dampingCurve_of_ge (hp : 0 ≤ p) {D : ℝ} (hD : 1 - p ^ 2 ≤ D) : dampingCurve p D = 0 := by
  unfold dampingCurve
  split_ifs with h
  · have hD' : D = 1 - p ^ 2 := le_antisymm h hD
    rw [hD', dampingPopulation, show 1 - (1 - p ^ 2) = p ^ 2 by ring, Real.sqrt_sq hp, sub_self]
    simp [binaryEntropy_zero']
  · rfl

theorem dampingCurve_nonneg (hp : 1 / 2 ≤ p) (hp1 : p < 1) {D : ℝ} (hD0 : 0 ≤ D) :
    0 ≤ dampingCurve p D := by
  unfold dampingCurve
  split_ifs with h
  · obtain ⟨h0, h1⟩ := dampingPopulation_mem hp hp1 hD0 h
    exact Known.binaryEntropy_nonneg h0 (by linarith)
  · rfl

theorem dampingPopulation_continuous : Continuous (dampingPopulation p) := by
  unfold dampingPopulation; fun_prop

theorem dampingCurve_continuousOn (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    ContinuousOn (dampingCurve p) (Icc 0 (1 - p ^ 2)) := by
  have hc : ContinuousOn (fun D => binEntropy (dampingPopulation p D) / Real.log 2)
      (Icc 0 (1 - p ^ 2)) :=
    ((binEntropy_continuous.comp dampingPopulation_continuous).div_const _).continuousOn
  refine hc.congr fun D hD => ?_
  obtain ⟨h0, h1⟩ := dampingPopulation_mem hp hp1 hD.1 hD.2
  simp only [dampingCurve, if_pos hD.2]
  exact binaryEntropy_nats h0 (by linarith)

theorem slope_deriv_den_pos (hp1 : p < 1) {D : ℝ} (hD : D < 1) :
    0 < 2 * (1 - p) * (Real.sqrt (1 - D)) ^ 3 * Real.log 2 := by
  have hz : 0 < Real.sqrt (1 - D) := Real.sqrt_pos.mpr (by linarith)
  have hr : 0 < 1 - p := by linarith
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

theorem p35_of_bias (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hb : 2 ≤ biasFunction p) : 3 / 5 ≤ p := by
  by_contra h
  push_neg at h
  have hlt := biasFunction_strictMono ⟨hp, hp1⟩ ⟨by norm_num, by norm_num⟩ h
  have hlog : Real.log ((3 / 5 : ℝ) / (1 - 3 / 5)) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 / 5) / (1 - 3 / 5))
    norm_num at this ⊢; linarith
  have : biasFunction (3 / 5) ≤ 9 / 50 := by
    unfold biasFunction; nlinarith
  linarith

/-- The amplitude-damping curve is convex on `[0, ∞)` when `p²ln(p/(1-p)) ≥ 2`. -/
theorem dampingCurve_convex (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hb : 2 ≤ biasFunction p) :
    ConvexOn ℝ (Ici 0) (dampingCurve p) := by
  set D0 := 1 - p ^ 2 with hD0def
  have hD0 : 0 < D0 := by nlinarith
  have hcont := dampingCurve_continuousOn hp hp1
  have hderiv : ∀ x ∈ Ioo 0 D0, HasDerivAt (dampingCurve p) (dampingSlope p x) x :=
    fun x hx => dampingCurve_hasDerivAt hp hp1 hx.1.le hx.2
  have hsd : ∀ x ∈ Ioo 0 D0, HasDerivAt (dampingSlope p)
      (dampingCurvatureNumerator p x / (2 * (1 - p) * (Real.sqrt (1 - x)) ^ 3 * Real.log 2)) x :=
    fun x hx => dampingSlope_hasDerivAt hp hp1 hx.1.le hx.2
  have hN0 : 0 ≤ dampingCurvatureNumerator p 0 := by
    rw [dampingCurvatureNumerator_zero hp hp1]
    exact div_nonneg (by linarith) (by linarith)
  have hN : ∀ x ∈ Ioo 0 D0, 0 < dampingCurvatureNumerator p x := fun x hx =>
    hN0.trans_lt (dampingCurvatureNumerator_strictMono hp hp1 ⟨le_rfl, hD0⟩ ⟨hx.1.le, hx.2⟩ hx.1)
  have hmono : MonotoneOn (dampingSlope p) (Ioo 0 D0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 D0)
    · exact fun x hx => (hsd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun x hx => (hsd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hsd x hx).deriv]
      exact div_nonneg (hN x hx).le (slope_deriv_den_pos hp1 (by nlinarith [hx.2, sq_nonneg p])).le
  have hconv : ConvexOn ℝ (Icc 0 D0) (dampingCurve p) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 D0) hcont
    · rw [interior_Icc]; exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
      exact hmono hx hy hxy
  have hf0 : ∀ t, D0 ≤ t → dampingCurve p t = 0 := fun t ht => dampingCurve_of_ge (by linarith) ht
  have hfnn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ dampingCurve p t := fun ht => dampingCurve_nonneg hp hp1 ht
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_Ici 0, ?_⟩
  intro x y z hx hz hxy hyz
  have hx' : 0 ≤ x := hx
  by_cases hyD : D0 ≤ y
  · have e1 := hf0 y hyD
    have e2 := hf0 z (hyD.trans hyz.le)
    rw [e1, e2]
    have hx0 := hfnn hx'
    have h1 : (0 - dampingCurve p x) / (y - x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h2 : ((0 : ℝ) - 0) / (z - y) = 0 := by simp
    linarith
  push_neg at hyD
  by_cases hzD : z ≤ D0
  · exact hconv.slope_mono_adjacent ⟨hx', by linarith⟩ ⟨by linarith, hzD⟩ hxy hyz
  push_neg at hzD
  have h1 := hconv.slope_mono_adjacent (x := x) (y := y) (z := D0) ⟨hx', by linarith⟩
    ⟨hD0.le, le_rfl⟩ hxy hyD
  rw [hf0 D0 le_rfl] at h1
  rw [hf0 z hzD.le]
  refine h1.trans ?_
  rw [zero_sub, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (hfnn (by linarith : (0 : ℝ) ≤ y)) (by linarith) (by linarith)

/-- **Theorem 3(2).** If `p²ln(p/(1-p)) ≥ 2` (i.e. `p ≥ p_*`), then `E₁(p,·) = A(p,·)` on
`[0, ∞)` and it is convex there. -/
theorem thm3_part2 (hp : 1 / 2 ≤ p) (hp1 : p < 1) (hb : 2 ≤ biasFunction p) :
    (∀ D, 0 ≤ D → E1 p D = dampingCurve p D) ∧ ConvexOn ℝ (Ici 0) (E1 p) := by
  have h35 := p35_of_bias hp hp1 hb
  have heq : ∀ D, 0 ≤ D → E1 p D = dampingCurve p D := fun D hD => thm2_part1 h35 hp1 hD
  exact ⟨heq, (dampingCurve_convex hp hp1 hb).congr fun D hD => (heq D hD).symm⟩

/-- The threshold `p_*` and the equivalence `p < p_* ↔ p²ln(p/(1-p)) < 2` on `[1/2, 1)`. -/
theorem thm3_threshold :
    ∃ ps, ps ∈ Ioo (915693 / 10 ^ 6 : ℝ) (915694 / 10 ^ 6) ∧ biasFunction ps = 2 ∧
      ∀ q ∈ Ico (1 / 2 : ℝ) 1, (biasFunction q < 2 ↔ q < ps) := by
  obtain ⟨ps, hps, he, -⟩ := exists_biasThreshold
  refine ⟨ps, hps, he, fun q hq => ?_⟩
  have hpsI : ps ∈ Ico (1 / 2 : ℝ) 1 := ⟨by linarith [hps.1], by linarith [hps.2]⟩
  rw [← he]
  exact biasFunction_strictMono.lt_iff_lt hq hpsI

theorem Dstar_pos (hp : 1 / 2 ≤ p) (hp35 : p < 3 / 5) : 0 < Dstar p := by
  have hr : 0 < 1 - p := by linarith
  have hQ : Qp p < 1 - p := by unfold Qp; nlinarith
  have hs : Real.sqrt ((1 - p) * Qp p) < 1 - p := by
    rw [Real.sqrt_lt' hr]; nlinarith [Qp_pos hp35]
  have hs0 := Real.sqrt_nonneg ((1 - p) * Qp p)
  unfold Dstar; nlinarith

/-- **Theorem 3(1).** If `1/2 ≤ p < 1` and `p²ln(p/(1-p)) < 2` (i.e. `p < p_*`), then
`E₁(p,·)` is strictly concave on some `[0, δ]`, and for every `0 < D ≤ δ`,
`R_Q(p,D) ≤ E₂(p,D)/2 ≤ (A(p,0) + A(p,2D))/2 < A(p,D) = E₁(p,D)` (given the cited coding
theorem). -/
theorem thm3_part1 (hDHW : DHWAchievability) (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hb : biasFunction p < 2) :
    ∃ δ > 0, StrictConcaveOn ℝ (Icc 0 δ) (E1 p) ∧
      ∀ D, 0 < D → D ≤ δ →
        RQ (qw p) D ≤ Eq p 2 D / 2 ∧
        Eq p 2 D / 2 ≤ (dampingCurve p 0 + dampingCurve p (2 * D)) / 2 ∧
        (dampingCurve p 0 + dampingCurve p (2 * D)) / 2 < dampingCurve p D ∧
        dampingCurve p D = E1 p D := by
  set D0 := 1 - p ^ 2 with hD0def
  have hD0 : 0 < D0 := by nlinarith
  have hr : 0 < 1 - p := by linarith
  -- the curvature numerator is negative near `0`
  have hN0 : dampingCurvatureNumerator p 0 < 0 := by
    rw [dampingCurvatureNumerator_zero hp hp1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hq0 := dampingPopulation_zero hp1
  have hqc : Continuous (dampingPopulation p) := dampingPopulation_continuous
  have hNc : ContinuousAt (dampingCurvatureNumerator p) 0 := by
    have h1 : (1 : ℝ) - dampingPopulation p 0 ≠ 0 := by rw [hq0]; exact (by linarith : (0 : ℝ) < 1 - (1 - p)).ne'
    have h2 : dampingPopulation p 0 ≠ 0 := by rw [hq0]; exact hr.ne'
    unfold dampingCurvatureNumerator
    apply ContinuousAt.sub
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log
      · exact ((continuous_const.sub hqc).continuousAt).div hqc.continuousAt h2
      · exact div_ne_zero h1 h2
    · exact ContinuousAt.div ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub continuous_id))).continuousAt) ((continuous_const.sub hqc).continuousAt) h1
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.mp (hNc.eventually (Iio_mem_nhds hN0))
  -- the exact-equality range
  set δ1 := if p < 3 / 5 then Dstar p else D0 with hδ1
  have hδ1pos : 0 < δ1 := by
    rw [hδ1]; split_ifs with h
    · exact Dstar_pos hp h
    · exact hD0
  set δ := min (ε / 4) (min (D0 / 4) δ1) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) hδ1pos)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδD0 : δ ≤ D0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδδ1 : δ ≤ δ1 := (min_le_right _ _).trans (min_le_right _ _)
  have hEq : EqOn (dampingCurve p) (E1 p) (Icc 0 δ) := by
    intro D hD
    by_cases h35 : p < 3 / 5
    · have : D ≤ Dstar p := by
        have := hD.2.trans hδδ1; rwa [hδ1, if_pos h35] at this
      exact (thm2_part2 hp h35 hD.1 this).symm
    · push_neg at h35; exact (thm2_part1 h35 hp1 hD.1).symm
  -- strict concavity of `A` on `[0, 2δ]`
  have hderiv : ∀ x ∈ Ioo 0 (2 * δ), HasDerivAt (dampingCurve p) (dampingSlope p x) x :=
    fun x hx => dampingCurve_hasDerivAt hp hp1 hx.1.le (by linarith [hx.2])
  have hsd : ∀ x ∈ Ioo 0 (2 * δ), HasDerivAt (dampingSlope p)
      (dampingCurvatureNumerator p x / (2 * (1 - p) * (Real.sqrt (1 - x)) ^ 3 * Real.log 2)) x :=
    fun x hx => dampingSlope_hasDerivAt hp hp1 hx.1.le (by linarith [hx.2])
  have hanti : StrictAntiOn (dampingSlope p) (Ioo 0 (2 * δ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * δ))
    · exact fun x hx => (hsd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hsd x hx).deriv]
      have hNx : dampingCurvatureNumerator p x < 0 := by
        have := hεN (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])
        exact this
      exact div_neg_of_neg_of_pos hNx (slope_deriv_den_pos hp1 (by nlinarith [hx.2, sq_nonneg p]))
  have hconc : StrictConcaveOn ℝ (Icc 0 (2 * δ)) (dampingCurve p) := by
    apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (2 * δ))
      ((dampingCurve_continuousOn hp hp1).mono (Icc_subset_Icc le_rfl (by linarith)))
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact hanti hx hy hxy
  refine ⟨δ, hδpos, (hconc.subset (Icc_subset_Icc le_rfl (by linarith)) (convex_Icc 0 δ)).congr hEq,
    fun D hD hDδ => ⟨?_, ?_, ?_, hEq ⟨hD.le, hDδ⟩⟩⟩
  · have hR := hDHW (Fin 2) (qw p) (qw_nonneg (by linarith) hp1.le) (sum_qw' p) 2 (by norm_num) D
      hD.le (by linarith [sq_nonneg p])
    show RQ (qw p) D ≤ Ek (qw p) 2 D / 2
    simpa using hR
  · -- the two-copy witness `id ⊗ N_AD(ℓ)` at one-copy distortion `2D`
    have h2D : 2 * D ≤ D0 := by linarith
    have hz : p ≤ Real.sqrt (1 - 2 * D) := by
      have := Real.sqrt_le_sqrt (show p ^ 2 ≤ 1 - 2 * D by linarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hz1 : Real.sqrt (1 - 2 * D) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    set ℓ := (Real.sqrt (1 - 2 * D) - p) / (1 - p)
    have hℓ0 : 0 ≤ ℓ := div_nonneg (by linarith) hr.le
    have hℓ1 : ℓ ≤ 1 := by rw [div_le_one hr]; linarith
    have hl : ℓ ^ 2 ≤ 1 := by nlinarith
    have hpl : p + (1 - p) * ℓ = Real.sqrt (1 - 2 * D) := by
      simp only [ℓ]; field_simp; ring
    have hE := E2_le_twoP (by linarith) hp1.le hl
    rw [hpl, Real.sq_sqrt (by linarith [sq_nonneg p]), show (1 - (1 - 2 * D)) / 2 = D by ring] at hE
    have hA0 : dampingCurve p 0 = binaryEntropy p := by
      rw [dampingCurve, if_pos (by linarith), hq0, binaryEntropy_symm]
    have hA2 : dampingCurve p (2 * D) = binaryEntropy ((1 - p) * ℓ ^ 2) := by
      rw [dampingCurve, if_pos h2D]
      congr 1
      simp only [dampingPopulation, ℓ]
      field_simp
    rw [hA0, hA2]
    linarith
  · have hmem0 : (0 : ℝ) ∈ Icc 0 (2 * δ) := ⟨le_rfl, by linarith⟩
    have hmem2 : 2 * D ∈ Icc 0 (2 * δ) := ⟨by linarith, by linarith⟩
    have := hconc.2 hmem0 hmem2 (by linarith : (0 : ℝ) ≠ 2 * D) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [show 1 / 2 * (2 * D) = D by ring] at this
    linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
