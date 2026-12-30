import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineVague

/-! Equivalence of the two inward coordinates in the Poisson edge limit. -/

open scoped BigOperators BoundedContinuousFunction ENNReal Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private noncomputable def inwardRootMap (B x : ℝ) : ℝ :=
  2 * (Real.sqrt B - Real.sqrt (B - x * Real.sqrt B))

private lemma continuous_inwardRootMap (B : ℝ) : Continuous (inwardRootMap B) := by
  unfold inwardRootMap
  fun_prop

private lemma inwardRootMap_apply_peakCoord {B u : ℝ} (hB : 0 < B) :
    inwardRootMap B (peakCoord B u) = 2 * (Real.sqrt B - Real.sqrt u) := by
  unfold inwardRootMap peakCoord
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hB).ne', sub_sub_cancel]

/-- The optimizer's rescaled input measure in inward root coordinates. -/
noncomputable def rootPeakMeasure {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : Measure ℝ :=
  (peakMeasure opt).map (inwardRootMap (A + lam₀))

theorem rootPeakMeasure_eq_sum {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    rootPeakMeasure opt =
      ∑ i : Fin opt.k,
        ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) •
          Measure.dirac (2 * (Real.sqrt (A + lam₀) - Real.sqrt (opt.pts i + lam₀))) := by
  let B := A + lam₀
  let g := inwardRootMap B
  have hg : Measurable g := (continuous_inwardRootMap B).measurable
  have hB : 0 < B := add_pos_of_pos_of_nonneg hA hlam
  unfold rootPeakMeasure peakMeasure
  change Measure.map g _ = _
  induction (Finset.univ : Finset (Fin opt.k)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Measure.map_add _ _ hg, ih, Measure.map_smul _ hg.aemeasurable,
      Measure.map_dirac' hg]
    have hgi : g (peakCoord (A + lam₀) (opt.pts i + lam₀)) =
        2 * (Real.sqrt (A + lam₀) - Real.sqrt (opt.pts i + lam₀)) :=
      inwardRootMap_apply_peakCoord hB
    rw [hgi]

private lemma peakMeasure_ae_Icc {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    ∀ᵐ x ∂peakMeasure opt, x ∈ Icc (0 : ℝ) (Real.sqrt (A + lam₀)) := by
  classical
  have hB := add_pos_of_pos_of_nonneg hA hlam
  have hs := Real.sqrt_pos.mpr hB
  have hzero : peakMeasure opt (Icc (0 : ℝ) (Real.sqrt (A + lam₀)))ᶜ = 0 := by
    rw [peakMeasure_apply_set opt measurableSet_Icc.compl]
    refine Finset.sum_eq_zero fun i hi => False.elim ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply hi
    constructor
    · exact div_nonneg (by linarith [(opt.pts_mem i).2]) hs.le
    · unfold peakCoord
      rw [div_le_iff₀ hs, ← pow_two, Real.sq_sqrt hB.le]
      linarith [(opt.pts_mem i).1]
  exact mem_ae_iff.mpr hzero

private lemma peakMeasure_isFinite {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) :
    IsFiniteMeasure (peakMeasure opt) := by
  refine ⟨?_⟩
  rw [peakMeasure_apply_set opt MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top

private lemma inwardRootMap_sub_le {B x : ℝ} (hB : 0 < B)
    (hx : x ∈ Icc (0 : ℝ) (Real.sqrt B)) :
    0 ≤ inwardRootMap B x - x ∧ inwardRootMap B x - x ≤ x ^ 2 / Real.sqrt B := by
  let u := B - x * Real.sqrt B
  have hs := Real.sqrt_pos.mpr hB
  have hu : 0 ≤ u := by
    have hg := mul_le_mul_of_nonneg_right hx.2 hs.le
    rw [← pow_two, Real.sq_sqrt hB.le] at hg
    exact sub_nonneg.mpr hg
  have huB : u ≤ B := sub_le_self _ (mul_nonneg hx.1 hs.le)
  have hcoord : peakCoord B u = x := by
    simp only [peakCoord, u, sub_sub_cancel]
    exact mul_div_cancel_right₀ _ hs.ne'
  have hroot := inward_root_coord_difference hB hu huB
  change 0 ≤ 2 * (Real.sqrt B - Real.sqrt u) - peakCoord B u ∧
    2 * (Real.sqrt B - Real.sqrt u) - peakCoord B u ≤ (peakCoord B u) ^ 2 / Real.sqrt B at hroot
  simpa only [hcoord, inwardRootMap, u] using hroot

/-- On a compact test, inward root and count coordinates have the same limit. -/
theorem rootPeakMeasure_tendsto_compact_test {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)) {ν : Measure ℝ}
    (hconv : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt n))
        atTop (𝓝 (∫ x, f x * Real.exp (-x) ∂ν)))
    {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂rootPeakMeasure (opt n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let B := fun n => A n + lam₀ n
  have hBpos (n : ℕ) : 0 < B n := add_pos_of_pos_of_nonneg (hA n) (hlam n)
  have hs_tend : Tendsto (fun n => Real.sqrt (B n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hS
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (hBpos n)), ← pow_two, Real.sq_sqrt (hBpos n).le]
    dsimp [B]
    linarith [hlam n]
  obtain ⟨R₀, hR₀⟩ := (show IsCompact (tsupport f) from hcompact).bddAbove
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hout (x : ℝ) (hx : R < x) : f x = 0 := by
    by_contra hf0
    exact (not_lt_of_ge ((hR₀ (subset_closure hf0)).trans (le_max_left _ _))) hx
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let C := (N : ℝ) * (3 * Real.exp 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let μ := fun n => peakMeasure (opt n)
  let g := fun n => inwardRootMap (B n)
  have hmap (n : ℕ) : ∫ x, f x ∂rootPeakMeasure (opt n) = ∫ x, f (g n x) ∂μ n := by
    unfold rootPeakMeasure
    exact integral_map (continuous_inwardRootMap _).measurable.aemeasurable hf.aestronglyMeasurable
  have hsmall : Tendsto (fun n => (∫ x, f (g n x) ∂μ n) - ∫ x, f x ∂μ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (C + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) (R + 1))
      hf.continuousOn
    obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    let δ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
    have hlarge : ∀ᶠ n in atTop, max (2 * (N : ℝ)) (R ^ 2 / δ + 1) ≤ Real.sqrt (B n) :=
      hs_tend.eventually_ge_atTop _
    filter_upwards [hlarge] with n hn
    have hmassE : μ n (Icc 0 R) ≤ ENNReal.ofReal C :=
      peakMeasure_compact_mass (hlam n) (hA n) (opt n) N hN (by
        have hle := (le_max_left _ _).trans hn
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
    have hmass : (μ n).real (Icc 0 R) ≤ C := by
      simpa only [Measure.real_def, ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmassE
    have hs : 0 < Real.sqrt (B n) := Real.sqrt_pos.mpr (hBpos n)
    have hδsmall : R ^ 2 / Real.sqrt (B n) < δ := by
      have hbig : R ^ 2 / δ < Real.sqrt (B n) := by linarith [(le_max_right _ _).trans hn]
      exact (div_lt_iff₀ hs).mpr (by linarith [(div_lt_iff₀ hδ).mp hbig])
    have hgood : ∀ᵐ x ∂μ n, |f (g n x) - f x| ≤ (Icc (0 : ℝ) R).indicator (fun _ => η) x := by
      filter_upwards [peakMeasure_ae_Icc (hlam n) (hA n) (opt n)] with x hx
      have ⟨hge, hdiff⟩ := inwardRootMap_sub_le (hBpos n) hx
      by_cases hxR : x ≤ R
      · have hDiff : g n x - x < δ := by
          exact hdiff.trans_lt ((div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hx.1 hxR 2) hs.le).trans_lt hδsmall)
        have hy_mem : g n x ∈ Icc (0 : ℝ) (R + 1) := by
          have hd1 : δ ≤ 1 := min_le_right _ _
          exact ⟨by linarith [hx.1], by linarith⟩
        have hx_mem : x ∈ Icc (0 : ℝ) (R + 1) := ⟨hx.1, by linarith⟩
        have hdist : dist (g n x) x < δ₀ := by
          rw [Real.dist_eq, abs_of_nonneg hge]
          exact hDiff.trans_le (min_le_left _ _)
        rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) R from ⟨hx.1, hxR⟩)]
        exact (by simpa only [Real.dist_eq] using
          (hδ₀_bd _ hy_mem _ hx_mem hdist).le)
      · have hxR' := lt_of_not_ge hxR
        rw [hout _ hxR', hout _ (hxR'.trans_le (sub_nonneg.mp hge)), sub_zero, abs_zero,
          indicator_of_notMem (show x ∉ Icc (0 : ℝ) R from fun h => hxR h.2)]
    letI : IsFiniteMeasure (μ n) := peakMeasure_isFinite (opt n)
    obtain ⟨U, hU⟩ := hcompact.exists_bound_of_continuous hf
    have hint_x : Integrable f (μ n) :=
      (integrable_const U).mono' hf.aestronglyMeasurable (Eventually.of_forall hU)
    have hint_g : Integrable (fun x => f (g n x)) (μ n) :=
      (integrable_const U).mono' (hf.comp (continuous_inwardRootMap _)).aestronglyMeasurable
        (Eventually.of_forall fun x => hU _)
    have hind : Integrable ((Icc (0 : ℝ) R).indicator (fun _ => η)) (μ n) :=
      (integrable_const η).indicator measurableSet_Icc
    have hdiff := (hint_g.sub hint_x).norm
    have hle := integral_mono_ae hdiff hind (hgood.mono fun x hx => by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hx)
    rw [← integral_sub hint_g hint_x, Real.dist_eq, sub_zero]
    have hnorm := norm_integral_le_integral_norm (f := fun x => f (g n x) - f x) (μ := μ n)
    rw [Real.norm_eq_abs] at hnorm
    have hind_val : ∫ x, (Icc (0 : ℝ) R).indicator (fun _ => η) x ∂μ n =
        (μ n).real (Icc 0 R) * η := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    refine (hnorm.trans (hle.trans_eq hind_val)).trans_lt ?_
    have hηeq : (C + 1) * η = ε := by dsimp [η]; field_simp [show C + 1 ≠ 0 by positivity]
    nlinarith [mul_le_mul_of_nonneg_right hmass hη.le]
  have h := (hsmall.add (peakMeasure_tendsto_compact_test hlam hA hS opt hconv hf hcompact))
  rw [zero_add] at h
  exact h.congr fun n => by rw [hmap]; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
