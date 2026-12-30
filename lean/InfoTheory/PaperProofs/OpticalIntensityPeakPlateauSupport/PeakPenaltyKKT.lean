import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.UniquenessAndAtomZero
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.TailLemma

/-! # Model A KKT optimality, differentiability, and unit-interval mass decay (Theorem 3, Step 1)

This module proves:
1. Concavity, strict positivity (`m > 0`), and unboundedness of `m ↦ (capMean m).toReal`.
2. Given a Model A optimizer `P` at `m > 0`, `capMean` is differentiable at `m` with
   `l := (capMean)'(m) > 0`, `∫ x, x ∂P = m`, KKT optimality
   `divergence (dens P) x ≤ a + l * x` for all `x ≥ 0` with `P`-a.e. equality,
   and the gap–KL inequality `info Q + klDiv (output Q) (output P) ≤ capMean m`.
3. Unit-interval mass bound `P.real (Icc u (u + 1)) ≤ exp (1/2 - a - l * u)` for all `u ≥ 0`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- `m ↦ (capMean m).toReal` is concave on `[0, ∞)`. -/
theorem capMean_concave : ConcaveOn ℝ (Ici 0) (fun t => (capMean t).toReal) := by
  refine ⟨convex_Ici 0, fun m₁ hm₁ m₂ hm₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  -- For any ε > 0, approximate `capMean m₁` and `capMean m₂` from below by feasible `P₁, P₂`
  -- and time-share with `share b P₁ P₂` (since `1 - b = a`).
  have hle : ∀ P₁ P₂ : Measure ℝ, Feasible (Ici 0) m₁ P₁ → Feasible (Ici 0) m₂ P₂ →
      a * (info P₁).toReal + b * (info P₂).toReal ≤ (capMean (a * m₁ + b * m₂)).toReal := by
    intro P₁ P₂ hP₁ hP₂
    have := hP₁.prob; have := hP₂.prob
    have h1b : 1 - b = a := by linarith
    have hfeas : Feasible (Ici 0) (a * m₁ + b * m₂) (share b P₁ P₂) := by
      have h := share_feasible hb (by linarith : b ≤ 1) hP₁ hP₂
      rwa [h1b] at h
    have hsh := info_share_ge (P := P₁) (Q := P₂) hb (by linarith : b ≤ 1)
    rw [h1b] at hsh
    have hfin1 : info P₁ ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m₁) (info_le_capacityOn hP₁)
    have hfin2 : info P₂ ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m₂) (info_le_capacityOn hP₂)
    have hle_enn : ENNReal.ofReal a * info P₁ + ENNReal.ofReal b * info P₂ ≤
        capMean (a * m₁ + b * m₂) := hsh.trans (info_le_capacityOn hfeas)
    have htoReal := ENNReal.toReal_mono (capMean_ne_top _) hle_enn
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at htoReal
    exact htoReal
  -- Pass to the supremum over `P₁` and `P₂`!
  have h1 : ∀ P₁ : Measure ℝ, Feasible (Ici 0) m₁ P₁ →
      a * (info P₁).toReal + b * (capMean m₂).toReal ≤ (capMean (a * m₁ + b * m₂)).toReal := by
    intro P₁ hP₁
    rcases eq_or_lt_of_le hb with rfl | hb0
    · simp only [zero_mul, add_zero]
      have hdir : Feasible (Ici 0) m₂ (Measure.dirac 0) :=
        ⟨Measure.dirac.isProbabilityMeasure,
          (ae_dirac_iff measurableSet_Ici).mpr (by simp),
          integrable_dirac (by norm_num), by rw [integral_dirac]; exact hm₂⟩
      simpa using hle P₁ (Measure.dirac 0) hP₁ hdir
    · suffices h : (capMean m₂).toReal ≤
          ((capMean (a * m₁ + b * m₂)).toReal - a * (info P₁).toReal) / b by
        have h' := (le_div_iff₀ hb0).mp h; linarith
      have hcap_le : capMean m₂ ≤ ENNReal.ofReal
          (((capMean (a * m₁ + b * m₂)).toReal - a * (info P₁).toReal) / b) := by
        refine iSup₂_le fun P₂ hP₂ => ?_
        have hfin2 : info P₂ ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m₂) (info_le_capacityOn hP₂)
        rw [← ENNReal.ofReal_toReal hfin2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hb0]
        linarith [hle P₁ P₂ hP₁ hP₂]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_le
      have hnn : 0 ≤ ((capMean (a * m₁ + b * m₂)).toReal - a * (info P₁).toReal) / b := by
        have hdir : Feasible (Ici 0) m₂ (Measure.dirac 0) :=
          ⟨Measure.dirac.isProbabilityMeasure,
            (ae_dirac_iff measurableSet_Ici).mpr (by simp),
            integrable_dirac (by norm_num), by rw [integral_dirac]; exact hm₂⟩
        have := hle P₁ (Measure.dirac 0) hP₁ hdir
        exact div_nonneg (by nlinarith [ENNReal.toReal_nonneg (a := info (Measure.dirac 0))]) hb0.le
      rwa [ENNReal.toReal_ofReal hnn] at htr
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp only [zero_mul, zero_add]
    have hdir : Feasible (Ici 0) m₁ (Measure.dirac 0) :=
      ⟨Measure.dirac.isProbabilityMeasure,
        (ae_dirac_iff measurableSet_Ici).mpr (by simp),
        integrable_dirac (by norm_num), by rw [integral_dirac]; exact hm₁⟩
    simpa using h1 (Measure.dirac 0) hdir
  · suffices h : (capMean m₁).toReal ≤
        ((capMean (a * m₁ + b * m₂)).toReal - b * (capMean m₂).toReal) / a by
      have h' := (le_div_iff₀ ha0).mp h; linarith
    have hcap_le : capMean m₁ ≤ ENNReal.ofReal
        (((capMean (a * m₁ + b * m₂)).toReal - b * (capMean m₂).toReal) / a) := by
      refine iSup₂_le fun P₁ hP₁ => ?_
      have hfin1 : info P₁ ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m₁) (info_le_capacityOn hP₁)
      rw [← ENNReal.ofReal_toReal hfin1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ ha0]
      linarith [h1 P₁ hP₁]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_le
    have hnn : 0 ≤ ((capMean (a * m₁ + b * m₂)).toReal - b * (capMean m₂).toReal) / a := by
      have hdir : Feasible (Ici 0) m₁ (Measure.dirac 0) :=
        ⟨Measure.dirac.isProbabilityMeasure,
          (ae_dirac_iff measurableSet_Ici).mpr (by simp),
          integrable_dirac (by norm_num), by rw [integral_dirac]; exact hm₁⟩
      have := h1 (Measure.dirac 0) hdir
      exact div_nonneg (by nlinarith [ENNReal.toReal_nonneg (a := info (Measure.dirac 0))]) ha0.le
    rwa [ENNReal.toReal_ofReal hnn] at htr

/-- For every `m > 0`, `0 < (capMean m).toReal`. -/
theorem capMean_pos {m : ℝ} (hm : 0 < m) : 0 < (capMean m).toReal := by
  set P := twoLevel (2 * m) (1 / 2)
  have hfeas : Feasible (Ici 0) m P :=
    twoLevel_feasible (by norm_num) (by norm_num)
      (by simp : (0 : ℝ) ∈ Ici 0) (show 2 * m ∈ Ici 0 by show 0 ≤ 2 * m; linarith)
      (by linarith)
  have hP_prob : IsProbabilityMeasure P := hfeas.prob
  have hpos : 0 < info P := by
    by_contra hle; push Not at hle
    have h0 : info P = 0 := nonpos_iff_eq_zero.mp hle
    rw [info_eq_lintegral, twoLevel_lintegral] at h0
    have h1 : klDiv (gaussianReal 0 1) (output P) = 0 := by
      have := (add_eq_zero.mp h0).1
      rcases mul_eq_zero.mp this with hc | hc
      · norm_num at hc
      · exact hc
    have h2 : klDiv (gaussianReal (2 * m) 1) (output P) = 0 := by
      have := (add_eq_zero.mp h0).2
      rcases mul_eq_zero.mp this with hc | hc
      · norm_num at hc
      · exact hc
    have hP : IsProbabilityMeasure P := hfeas.prob
    have heq1 : gaussianReal 0 1 = output P := klDiv_eq_zero_iff.mp h1
    have heq2 : gaussianReal (2 * m) 1 = output P := klDiv_eq_zero_iff.mp h2
    have hdir : output (Measure.dirac 0) = output (Measure.dirac (2 * m)) := by
      have hout : ∀ x : ℝ, output (Measure.dirac x) = gaussianReal x 1 := fun x => by
        ext s hs; rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, lintegral_dirac, channel_apply]
      rw [hout 0, hout (2 * m), heq1, heq2]
    have hdd := output_injective hdir
    have h00 := congrArg (fun μ : Measure ℝ => μ {0}) hdd
    rw [Measure.dirac_apply' 0 (measurableSet_singleton 0),
      Measure.dirac_apply' (2 * m) (measurableSet_singleton 0),
      Set.indicator_of_mem (mem_singleton (0 : ℝ)),
      Set.indicator_of_notMem (show (2 * m : ℝ) ∉ ({0} : Set ℝ) from fun h => by
        rw [mem_singleton_iff] at h; linarith), Pi.one_apply] at h00
    exact one_ne_zero h00
  have hle := info_le_capacityOn hfeas
  exact ENNReal.toReal_pos (hpos.trans_le hle).ne' (capMean_ne_top m)

/-- Uniform input on `[0, T]` gives `capMean (T / 2) ≥ log T - normalEntropy`. -/
theorem capMean_ge_log_sub_normalEntropy {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (Real.log T - normalEntropy) ≤ capMean (T / 2) := by
  set U : Measure ℝ := ENNReal.ofReal (1 / T) • volume.restrict (Icc 0 T)
  have hU_prob : IsProbabilityMeasure U := by
    constructor
    simp only [U, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hT.ne', ENNReal.ofReal_one]
  have hU_feas : Feasible (Ici 0) (T / 2) U := by
    refine ⟨hU_prob, ?_, ?_, ?_⟩
    · simp only [U]
      exact Measure.ae_smul_measure (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => hx.1) _
    · exact (continuous_id.integrableOn_Icc.integrable).smul_measure ENNReal.ofReal_ne_top
    · simp only [U, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / T),
        smul_eq_mul]
      have hint : ∫ x in Icc 0 T, x = T ^ 2 / 2 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
          integral_id]
        ring
      rw [hint]; field_simp [hT.ne']; linarith
  -- Output density of `U` is `≤ 1 / T` everywhere!
  have hdens_le : ∀ y : ℝ, dens U y ≤ 1 / T := fun y => by
    unfold dens
    simp only [U, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / T),
      smul_eq_mul]
    have h1 : ∫ x in Icc 0 T, normalPdf (y - x) ≤ ∫ x, normalPdf (y - x) :=
      setIntegral_le_integral (integrable_normalPdf.comp_sub_left y)
        (ae_of_all _ fun x => (normalPdf_pos _).le)
    have h2 : ∫ x, normalPdf (y - x) = 1 := by
      have hsub := integral_sub_left_eq_self (μ := volume) normalPdf y
      rw [hsub, integral_normalPdf]
    rw [h2] at h1
    nlinarith [div_pos one_pos hT]
  have hdiv_ge : ∀ x : ℝ, Real.log T - normalEntropy ≤ divergence (dens U) x := fun x => by
    rw [divergence_eq_neg_normalEntropy (log_dens_integrable U x)]
    have hlog_le : ∀ z : ℝ, Real.log (dens U (x + z)) ≤ -Real.log T := fun z => by
      have h := Real.log_le_log (dens_pos U (x + z)) (hdens_le (x + z))
      rwa [one_div, Real.log_inv] at h
    have hint_le := integral_mono (log_dens_integrable U x) (integrable_const (-Real.log T)) hlog_le
    rw [integral_const, probReal_univ, one_smul] at hint_le
    linarith
  have hinfo_ge : ENNReal.ofReal (Real.log T - normalEntropy) ≤ info U := by
    rw [info_eq_lintegral]
    have h1 : ∫⁻ _ , ENNReal.ofReal (Real.log T - normalEntropy) ∂U ≤
        ∫⁻ x, klDiv (gaussianReal x 1) (output U) ∂U :=
      lintegral_mono fun x => by rw [klDiv_output U x]; exact ENNReal.ofReal_le_ofReal (hdiv_ge x)
    simpa [measure_univ] using h1
  exact hinfo_ge.trans (info_le_capacityOn hU_feas)

/-- `capMean` is unbounded as `m → ∞`. -/
theorem capMean_unbounded (B : ℝ) : ∃ t > 0, B < (capMean t).toReal := by
  set T := Real.exp (max B 0 + normalEntropy + 1)
  have hT : 0 < T := Real.exp_pos _
  refine ⟨T / 2, by positivity, ?_⟩
  have h1 := capMean_ge_log_sub_normalEntropy hT
  have h2 := ENNReal.toReal_mono (capMean_ne_top (T / 2)) h1
  have hlogT : Real.log T - normalEntropy = max B 0 + 1 := by
    simp only [T, Real.log_exp]; ring
  rw [hlogT, ENNReal.toReal_ofReal (by linarith [le_max_right B 0])] at h2
  linarith [le_max_left B 0]

/-- Any supergradient `l` of `capMean` at `m > 0` gives the Model A KKT inequality for an optimizer `P`. -/
private lemma modelA_kkt_of_supergrad {m l : ℝ} {P : Measure ℝ}
    (hm : 0 < m) (hP : Feasible (Ici 0) m P) (hopt : info P = capMean m)
    (hsup : ∀ t ≥ 0, (capMean t).toReal ≤ (capMean m).toReal + l * (t - m)) :
    let a := (capMean m).toReal - l * m
    0 < l ∧ 0 ≤ a ∧ (∫ x, x ∂P = m) ∧
      (∀ x ≥ 0, divergence (dens P) x ≤ a + l * x) ∧
      (∀ᵐ x ∂P, divergence (dens P) x = a + l * x) := by
  intro a
  have := hP.prob
  -- 1. `l > 0` from unboundedness of `capMean`:
  have hl_pos : 0 < l := by
    by_contra hle; push Not at hle
    obtain ⟨t, ht0, hgt⟩ := capMean_unbounded (max (capMean m).toReal 0 + |l| * m + 1)
    have h1 := hsup t ht0.le
    have hlt : l * (t - m) ≤ |l| * m := by
      have : l * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ht0.le
      have : -l * m ≤ |l| * m := mul_le_mul_of_nonneg_right (neg_le_abs l) hm.le
      linarith
    linarith [le_max_left (capMean m).toReal 0]
  -- 2. `a ≥ 0` from `t = 0`:
  have ha_nn : 0 ≤ a := by
    have h0 := hsup 0 le_rfl
    have hcap0 : 0 ≤ (capMean 0).toReal := ENNReal.toReal_nonneg
    simp only [a]; linarith
  -- 3. For every `x ≥ 0`, `divergence (dens P) x ≤ a + l * x` via `share t P (Measure.dirac x)`:
  have hkkt : ∀ x ≥ 0, divergence (dens P) x ≤ a + l * x := by
    intro x hx
    set Q := Measure.dirac x
    have hQ : Feasible (Ici 0) x Q :=
      ⟨Measure.dirac.isProbabilityMeasure,
        (ae_dirac_iff measurableSet_Ici).mpr (show x ∈ Ici 0 from hx),
        integrable_dirac (by norm_num), by rw [integral_dirac]⟩
    have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
        divergence (dens (share t P Q)) x ≤ a + l * x := by
      intro t ht
      haveI : IsProbabilityMeasure (share t P Q) := share_prob ht.1.le ht.2.le
      have hsh_feas : Feasible (Ici 0) ((1 - t) * m + t * x) (share t P Q) :=
        share_feasible ht.1.le ht.2.le hP hQ
      have hmt_nn : 0 ≤ (1 - t) * m + t * x :=
        add_nonneg (mul_nonneg (by linarith [ht.2]) hm.le) (mul_nonneg ht.1.le hx)
      have hsh_info := share_info_ge (P := P) (Q := Q) ht.1.le ht.2.le
      have hcap_le : info (share t P Q) ≤ capMean ((1 - t) * m + t * x) :=
        info_le_capacityOn hsh_feas
      have hcomb := hsh_info.trans hcap_le
      rw [hopt, lintegral_dirac, klDiv_output (share t P Q) x] at hcomb
      have htr := ENNReal.toReal_mono (capMean_ne_top _) hcomb
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (capMean_ne_top m))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith [ht.2]), ENNReal.toReal_ofReal ht.1.le,
        ENNReal.toReal_ofReal (infoDens_nonneg (share t P Q) x)] at htr
      have hsup_t := hsup ((1 - t) * m + t * x) hmt_nn
      have hdiff : (1 - t) * m + t * x - m = t * (x - m) := by ring
      rw [hdiff] at hsup_t
      have hmul : t * divergence (dens (share t P Q)) x ≤ t * (a + l * x) := by
        simp only [a]; linarith
      exact le_of_mul_le_mul_left hmul ht.1
    have htend := tendsto_divergence_share (P := P) (Q := Q) x
    have hev : ∀ᶠ n : ℕ in atTop, divergence (dens (share (1 / ((n : ℝ) + 2)) P Q)) x ≤ a + l * x :=
      Eventually.of_forall fun n : ℕ => hstep (1 / ((n : ℝ) + 2))
        ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    exact le_of_tendsto htend hev
  -- 4. Integrate `a + l * x - divergence (dens P) x ≥ 0` against `P`:
  have hdiv_int : Integrable (fun x => divergence (dens P) x) P := by
    have hmeas : AEStronglyMeasurable (fun x => divergence (dens P) x) P := by
      have hconv := convexOn_half_sq_sub_dual P 0
      have hcont_g : Continuous (fun x => x ^ 2 / 2 - (divergence (dens P) x - 0 * x)) :=
        continuousOn_univ.mp (by
          have h := hconv.continuousOn_interior
          rwa [interior_univ] at h)
      have hcont_d : Continuous (fun x => divergence (dens P) x) := by
        have heq : (fun x => divergence (dens P) x) =
            fun x => x ^ 2 / 2 - (x ^ 2 / 2 - (divergence (dens P) x - 0 * x)) := by ext x; ring
        rw [heq]; exact ((continuous_pow 2).div_const 2).sub hcont_g
      exact hcont_d.aestronglyMeasurable
    refine Integrable.mono' ((integrable_const a).add (hP.integrable.const_mul l)) hmeas ?_
    filter_upwards [hP.mem] with x hx
    rw [Real.norm_of_nonneg (infoDens_nonneg P x)]
    exact hkkt x hx
  have hinfo_int : ∫ x, divergence (dens P) x ∂P = (capMean m).toReal := by
    have h1 : info P = ENNReal.ofReal (∫ x, divergence (dens P) x ∂P) := by
      rw [info_eq_lintegral]
      have heq : (fun x => klDiv (gaussianReal x 1) (output P)) =
          fun x => ENNReal.ofReal (divergence (dens P) x) := funext (klDiv_output P)
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hdiv_int
        (ae_of_all _ fun x => infoDens_nonneg P x)]
    rw [← hopt, h1, ENNReal.toReal_ofReal (integral_nonneg fun x => infoDens_nonneg P x)]
  have hdiff_nn : 0 ≤ᵐ[P] fun x => a + l * x - divergence (dens P) x := by
    filter_upwards [hP.mem] with x hx
    simp only [Pi.zero_apply]; linarith [hkkt x hx]
  have hdiff_int : Integrable (fun x => a + l * x - divergence (dens P) x) P :=
    ((integrable_const a).add (hP.integrable.const_mul l)).sub hdiv_int
  have hdiff_val : ∫ x, (a + l * x - divergence (dens P) x) ∂P = l * (∫ x, x ∂P - m) := by
    rw [integral_sub (f := fun x => a + l * x) (g := fun x => divergence (dens P) x)
        ((integrable_const a).add (hP.integrable.const_mul l)) hdiv_int,
      integral_add (f := fun _ => a) (g := fun x => l * x)
        (integrable_const a) (hP.integrable.const_mul l),
      integral_const, probReal_univ, one_smul, integral_const_mul, hinfo_int]
    simp only [a]; ring
  have hdiff_ge0 : 0 ≤ l * (∫ x, x ∂P - m) := by
    rw [← hdiff_val]; exact integral_nonneg_of_ae hdiff_nn
  have hmean_eq : ∫ x, x ∂P = m := le_antisymm hP.mean (by nlinarith)
  have hdiff_zero : ∫ x, (a + l * x - divergence (dens P) x) ∂P = 0 := by
    rw [hdiff_val, hmean_eq, sub_self, mul_zero]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hae_eq : ∀ᵐ x ∂P, divergence (dens P) x = a + l * x :=
    hae_zero.mono fun x hx => by simp only [Pi.zero_apply] at hx; linarith
  exact ⟨hl_pos, ha_nn, hmean_eq, hkkt, hae_eq⟩

/-- **Step 1 of Theorem 3:** For `m > 0` and a Model A optimizer `P`, `capMean` is
differentiable at `m` with `l > 0`, `P` satisfies KKT optimality with `∫ x, x ∂P = m`,
and `info Q + klDiv (output Q) (output P) ≤ capMean m` for every feasible `Q`. -/
theorem modelA_kkt_and_deriv {m : ℝ} {P : Measure ℝ} (hm : 0 < m)
    (hP : Feasible (Ici 0) m P) (hopt : info P = capMean m) :
    ∃ l > 0, let a := (capMean m).toReal - l * m
      0 ≤ a ∧
      HasDerivAt (fun t => (capMean t).toReal) l m ∧
      (∫ x, x ∂P = m) ∧
      (∀ x ≥ 0, divergence (dens P) x ≤ a + l * x) ∧
      (∀ᵐ x ∂P, divergence (dens P) x = a + l * x) ∧
      (∀ Q, Feasible (Ici 0) m Q → info Q + klDiv (output Q) (output P) ≤ capMean m) := by
  have := hP.prob
  set f : ℝ → ℝ := fun t => (capMean t).toReal
  have hf_conc : ConcaveOn ℝ (Ici 0) f := capMean_concave
  -- Concave slope inequality: for `0 ≤ t₁ < m < t₂`, `(f t₂ - f m)/(t₂ - m) ≤ (f m - f t₁)/(m - t₁)`
  have hslope_le : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < m → m < t₂ →
      (f t₂ - f m) / (t₂ - m) ≤ (f m - f t₁) / (m - t₁) := by
    intro t₁ t₂ ht₁ h1 h2
    set α := (t₂ - m) / (t₂ - t₁)
    set β := (m - t₁) / (t₂ - t₁)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    have hsum : α + β = 1 := by simp only [α, β]; field_simp [(by linarith : t₂ - t₁ ≠ 0)]; ring
    have hcomb : α * t₁ + β * t₂ = m := by simp only [α, β]; field_simp [(by linarith : t₂ - t₁ ≠ 0)]; ring
    have hc := hf_conc.2 (show t₁ ∈ Ici 0 from ht₁) (show t₂ ∈ Ici 0 by show 0 ≤ t₂; linarith) hα hβ hsum
    simp only [smul_eq_mul, hcomb] at hc
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ t₂ - t₁)
    have hsimp : (α * f t₁ + β * f t₂) * (t₂ - t₁) = (t₂ - m) * f t₁ + (m - t₁) * f t₂ := by
      simp only [α, β]; field_simp [(by linarith : t₂ - t₁ ≠ 0)]
    linarith
  set S_R : Set ℝ := (fun t => (f t - f m) / (t - m)) '' Ioi m
  set S_L : Set ℝ := (fun t => (f m - f t) / (m - t)) '' Ico 0 m
  have hSR_ne : S_R.Nonempty := ⟨(f (m + 1) - f m) / (m + 1 - m), m + 1, by simp, rfl⟩
  have hSL_ne : S_L.Nonempty := ⟨(f m - f 0) / (m - 0), 0, ⟨le_rfl, hm⟩, rfl⟩
  have hSR_bdd : BddAbove S_R := ⟨(f m - f 0) / (m - 0), by
    rintro _ ⟨t₂, ht₂, rfl⟩; exact hslope_le 0 t₂ le_rfl hm ht₂⟩
  have hSL_bdd : BddBelow S_L := ⟨(f (m + 1) - f m) / (m + 1 - m), by
    rintro _ ⟨t₁, ht₁, rfl⟩; exact hslope_le t₁ (m + 1) ht₁.1 ht₁.2 (by linarith)⟩
  set l_R := sSup S_R
  set l_L := sInf S_L
  have hl_le : l_R ≤ l_L := by
    refine csSup_le hSR_ne ?_
    rintro _ ⟨t₂, ht₂, rfl⟩
    refine le_csInf hSL_ne ?_
    rintro _ ⟨t₁, ht₁, rfl⟩
    exact hslope_le t₁ t₂ ht₁.1 ht₁.2 ht₂
  -- Every `l ∈ Icc l_R l_L` is a supergradient of `f` at `m`:
  have his_sup : ∀ l ∈ Icc l_R l_L, ∀ t ≥ 0, f t ≤ f m + l * (t - m) := by
    intro l hl t ht
    rcases lt_trichotomy t m with hlt | rfl | hgt
    · have h1 : l ≤ (f m - f t) / (m - t) := hl.2.trans (csInf_le hSL_bdd ⟨t, ⟨ht, hlt⟩, rfl⟩)
      have h2 := (le_div_iff₀ (sub_pos.mpr hlt)).mp h1
      linarith
    · simp
    · have h1 : (f t - f m) / (t - m) ≤ l := (le_csSup hSR_bdd ⟨t, hgt, rfl⟩).trans hl.1
      have h2 := (div_le_iff₀ (sub_pos.mpr hgt)).mp h1
      linarith
  -- Both `l_R` and `l_L` satisfy KKT equality `P`-a.e.; since `info P > 0`, `P` has two distinct
  -- equality points, forcing `l_R = l_L`!
  obtain ⟨hlR_pos, haR_nn, hmean_eq, hkktR, haeR⟩ :=
    modelA_kkt_of_supergrad hm hP hopt (his_sup l_R ⟨le_rfl, hl_le⟩)
  obtain ⟨_, _, _, _, haeL⟩ :=
    modelA_kkt_of_supergrad hm hP hopt (his_sup l_L ⟨hl_le, le_rfl⟩)
  have hl_eq : l_R = l_L := by
    by_contra hne
    have hboth : ∀ᵐ x ∂P, (f m - l_R * m) + l_R * x = (f m - l_L * m) + l_L * x :=
      (haeR.and haeL).mono fun x ⟨h1, h2⟩ => h1.symm.trans h2
    have hae_m : ∀ᵐ x ∂P, x = m := hboth.mono fun x hx => by
      have : (l_R - l_L) * (x - m) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne
      · linarith
    -- So `P = Measure.dirac m`, contradicting `info P = capMean m > 0`!
    have hP_dir : P = Measure.dirac m := by
      ext s hs
      rw [Measure.dirac_apply' m hs]
      by_cases hm_s : m ∈ s
      · rw [Set.indicator_of_mem hm_s, Pi.one_apply]
        have hsub : ∀ᵐ x ∂P, x ∈ s := hae_m.mono fun x hx => by rwa [hx]
        have hcompl : P sᶜ = 0 := by rw [ae_iff] at hsub; exact hsub
        have hadd := measure_add_measure_compl (μ := P) hs
        rw [hcompl, add_zero, measure_univ] at hadd
        exact hadd
      · rw [Set.indicator_of_notMem hm_s]
        have hsub : ∀ᵐ x ∂P, x ∉ s := hae_m.mono fun x hx => by rwa [hx]
        rw [ae_iff] at hsub
        convert hsub using 1; congr 1; ext x; simp
    have hinfo0 : info P = 0 := by
      rw [hP_dir, info_eq_lintegral, lintegral_dirac]
      have : output (Measure.dirac m) = gaussianReal m 1 := by
        ext s hs; rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, lintegral_dirac, channel_apply]
      rw [this, klDiv_self]
    have hpos := capMean_pos hm
    rw [← hopt, hinfo0, ENNReal.toReal_zero] at hpos
    linarith
  -- Now `l_R = l_L` implies `HasDerivAt f l_R m`!
  have hderiv : HasDerivAt f l_R m := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Pick `t₂ > m` with `l_R - ε < (f t₂ - f m)/(t₂ - m)` and `t₁ ∈ [0, m)` with `(f m - f t₁)/(m - t₁) < l_L + ε`
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, ht₂_gt⟩ := exists_lt_of_lt_csSup hSR_ne (show l_R - ε < l_R by linarith)
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_lt⟩ := exists_lt_of_csInf_lt hSL_ne (show l_L < l_L + ε by linarith)
    set δ := min (t₂ - m) (m - t₁)
    have hδ : 0 < δ := lt_min (sub_pos.mpr ht₂) (sub_pos.mpr ht₁.2)
    have hmem : Ioo (m - δ) (m + δ) \ {m} ∈ 𝓝[≠] m :=
      mem_nhdsWithin.mpr ⟨Ioo (m - δ) (m + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩,
        fun x hx => ⟨hx.1, hx.2⟩⟩
    filter_upwards [hmem] with t ht
    rw [Real.dist_eq, slope_def_field]
    have htm_gt0 : 0 ≤ t := by
      have : δ ≤ m - t₁ := min_le_right _ _
      linarith [ht.1.1, ht₁.1]
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · -- `t₁ < t < m`: `l_R ≤ (f t - f m)/(t - m) ≤ (f m - f t₁)/(m - t₁) < l_R + ε`
      have ht_gt : t₁ < t := by have : δ ≤ m - t₁ := min_le_right _ _; linarith [ht.1.1]
      have h1 : l_R ≤ (f t - f m) / (t - m) := by
        have := his_sup l_R ⟨le_rfl, hl_le⟩ t htm_gt0
        have hneg : t - m < 0 := sub_neg.mpr hlt
        rw [le_div_iff_of_neg hneg]; linarith
      have h2 : (f t - f m) / (t - m) ≤ (f m - f t₁) / (m - t₁) := by
        -- Concavity on `t₁ < t < m`:
        set α := (m - t) / (m - t₁)
        set β := (t - t₁) / (m - t₁)
        have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
        have hsum : α + β = 1 := by simp only [α, β]; field_simp [(by linarith : m - t₁ ≠ 0)]; ring
        have hcomb : α * t₁ + β * m = t := by simp only [α, β]; field_simp [(by linarith : m - t₁ ≠ 0)]; ring
        have hc := hf_conc.2 (show t₁ ∈ Ici 0 from ht₁.1) (show m ∈ Ici 0 from hm.le) hα hβ hsum
        simp only [smul_eq_mul, hcomb] at hc
        have hrew : (f t - f m) / (t - m) = (f m - f t) / (m - t) := by
          field_simp [(sub_ne_zero.mpr hlt.ne), (sub_ne_zero.mpr hlt.ne')]; ring
        rw [hrew, div_le_div_iff₀ (by linarith) (by linarith)]
        have hmul := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ m - t₁)
        have hsimp : (α * f t₁ + β * f m) * (m - t₁) = (m - t) * f t₁ + (t - t₁) * f m := by
          simp only [α, β]; field_simp [(by linarith : m - t₁ ≠ 0)]
        linarith
      rw [abs_lt]; constructor <;> linarith
    · -- `m < t < t₂`: `l_R - ε < (f t₂ - f m)/(t₂ - m) ≤ (f t - f m)/(t - m) ≤ l_R`
      have ht_lt : t < t₂ := by have : δ ≤ t₂ - m := min_le_left _ _; linarith [ht.1.2]
      have h1 : (f t - f m) / (t - m) ≤ l_R := by
        have := his_sup l_R ⟨le_rfl, hl_le⟩ t htm_gt0
        rw [div_le_iff₀ (sub_pos.mpr hgt)]; linarith
      have h2 : (f t₂ - f m) / (t₂ - m) ≤ (f t - f m) / (t - m) := by
        set α := (t₂ - t) / (t₂ - m)
        set β := (t - m) / (t₂ - m)
        have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
        have hsum : α + β = 1 := by simp only [α, β]; field_simp [(by linarith : t₂ - m ≠ 0)]; ring
        have hcomb : α * m + β * t₂ = t := by simp only [α, β]; field_simp [(by linarith : t₂ - m ≠ 0)]; ring
        have hc := hf_conc.2 (show m ∈ Ici 0 from hm.le) (show t₂ ∈ Ici 0 by show 0 ≤ t₂; linarith) hα hβ hsum
        simp only [smul_eq_mul, hcomb] at hc
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hmul := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ t₂ - m)
        have hsimp : (α * f m + β * f t₂) * (t₂ - m) = (t₂ - t) * f m + (t - m) * f t₂ := by
          simp only [α, β]; field_simp [(by linarith : t₂ - m ≠ 0)]
        linarith
      rw [abs_lt]; constructor <;> linarith
  refine ⟨l_R, hlR_pos, haR_nn, hderiv, hmean_eq, hkktR, haeR, fun Q hQ => ?_⟩
  have h1 := info_add_le_of_affine (P := P) subset_rfl hQ haR_nn hlR_pos.le hkktR
  have h2 : ENNReal.ofReal ((capMean m).toReal - l_R * m + l_R * m) = capMean m := by
    rw [sub_add_cancel, ENNReal.ofReal_toReal (capMean_ne_top m)]
  rwa [h2] at h1

/-- **Unit-interval mass bound:** for any Model A optimizer `P` with KKT parameters `(a, l)`,
`P.real (Icc u (u + 1)) ≤ exp (1 / 2 - a - l * u)` for all `u ≥ 0`. -/
theorem unit_interval_mass_le {P : Measure ℝ} [IsProbabilityMeasure P] {a l : ℝ} (hl : 0 < l)
    (hae : ∀ᵐ x ∂P, divergence (dens P) x = a + l * x) {u : ℝ} :
    P.real (Icc u (u + 1)) ≤ Real.exp (1 / 2 - a - l * u) := by
  by_cases hp0 : P (Icc u (u + 1)) = 0
  · rw [Measure.real, hp0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hp_pos : 0 < P.real (Icc u (u + 1)) :=
    ENNReal.toReal_pos hp0 (measure_ne_top _ _)
  -- There exists a KKT equality point `x ∈ Icc u (u + 1)`!
  have hex : ∃ x ∈ Icc u (u + 1), divergence (dens P) x = a + l * x := by
    by_contra hnone; push Not at hnone
    have hsub : Icc u (u + 1) ⊆ {x | divergence (dens P) x ≠ a + l * x} := hnone
    have h0 : P {x | divergence (dens P) x ≠ a + l * x} = 0 := by rwa [ae_iff] at hae
    exact hp0 (measure_mono_null hsub h0)
  obtain ⟨x, hx, hxe⟩ := hex
  set p := P.real (Icc u (u + 1))
  set Pc : Measure ℝ := (P (Icc u (u + 1)))⁻¹ • P.restrict (Icc u (u + 1))
  have hPc_prob : IsProbabilityMeasure Pc := by
    constructor
    simp only [Pc, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp0 (measure_ne_top _ _)
  -- For every `y`, `dens P y ≥ p * dens Pc y`:
  have hdens_ge : ∀ y : ℝ, p * dens Pc y ≤ dens P y := fun y => by
    unfold dens
    simp only [Pc, integral_smul_measure, smul_eq_mul]
    rw [ENNReal.toReal_inv, ← mul_assoc]
    have hcancel : p * (P (Icc u (u + 1))).toReal⁻¹ = 1 := mul_inv_cancel₀ hp_pos.ne'
    rw [hcancel, one_mul]
    exact setIntegral_le_integral (dens_integrable P y) (ae_of_all _ fun _ => (normalPdf_pos _).le)
  -- By `log(a / b) ≤ a / b - 1`, `∫ t, log (normalPdf (y - t)) ∂Pc ≤ log (dens Pc y)`!
  have hjensen : ∀ y : ℝ, ∫ t, Real.log (normalPdf (y - t)) ∂Pc ≤ Real.log (dens Pc y) := fun y => by
    have hlog_int : Integrable (fun t => Real.log (normalPdf (y - t))) Pc := by
      have hbd : ∀ t ∈ Icc u (u + 1), |Real.log (normalPdf (y - t))| ≤
          |Real.log (2 * Real.pi) / 2| + (|y| + |u| + 1) ^ 2 / 2 := fun t ht => by
        rw [log_normalPdf]
        have h1 : |y - t| ≤ |y| + |u| + 1 := by
          have : |t| ≤ |u| + 1 := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, neg_abs_le u, le_abs_self u]
          linarith [abs_sub y t]
        have h2 : (y - t) ^ 2 ≤ (|y| + |u| + 1) ^ 2 := by
          rw [← sq_abs (y - t)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc |-(Real.log (2 * Real.pi) / 2) - (y - t) ^ 2 / 2|
            ≤ |-(Real.log (2 * Real.pi) / 2)| + |(y - t) ^ 2 / 2| := abs_sub _ _
          _ = |Real.log (2 * Real.pi) / 2| + (y - t) ^ 2 / 2 := by
              rw [abs_neg, abs_of_nonneg (show 0 ≤ (y - t) ^ 2 / 2 by positivity)]
          _ ≤ |Real.log (2 * Real.pi) / 2| + (|y| + |u| + 1) ^ 2 / 2 := by linarith
      refine Integrable.mono' (integrable_const (|Real.log (2 * Real.pi) / 2| + (|y| + |u| + 1) ^ 2 / 2))
        ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).log
          (fun t => (normalPdf_pos _).ne')).aestronglyMeasurable ?_
      have hPc_mem : ∀ᵐ t ∂Pc, t ∈ Icc u (u + 1) :=
        Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
      filter_upwards [hPc_mem] with t ht
      rw [Real.norm_eq_abs]; exact hbd t ht
    have hpt : ∀ t : ℝ, Real.log (normalPdf (y - t)) - Real.log (dens Pc y) ≤
        normalPdf (y - t) / dens Pc y - 1 := fun t => by
      have h := Real.log_le_sub_one_of_pos (div_pos (normalPdf_pos (y - t)) (dens_pos Pc y))
      rwa [Real.log_div (normalPdf_pos _).ne' (dens_pos Pc y).ne'] at h
    have hmono := integral_mono (hlog_int.sub (integrable_const _))
      (((dens_integrable Pc y).div_const _).sub (integrable_const 1)) hpt
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hlog_int (integrable_const _),
      integral_sub ((dens_integrable Pc y).div_const _) (integrable_const 1),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_div] at hmono
    have hdiv1 : (∫ t, normalPdf (y - t) ∂Pc) / dens Pc y = 1 := div_self (dens_pos Pc y).ne'
    linarith
  -- Now bound `divergence (dens P) x`:
  have hdiv_le : divergence (dens P) x ≤ -Real.log p + 1 / 2 := by
    rw [divergence_eq_neg_normalEntropy (log_dens_integrable P x)]
    have hpt : ∀ z : ℝ, Real.log p + ∫ t, Real.log (normalPdf (x + z - t)) ∂Pc ≤
        Real.log (dens P (x + z)) := fun z => by
      have h1 := Real.log_le_log (mul_pos hp_pos (dens_pos Pc (x + z))) (hdens_ge (x + z))
      rw [Real.log_mul hp_pos.ne' (dens_pos Pc (x + z)).ne'] at h1
      linarith [hjensen (x + z)]
    -- Compute `∫ t, Real.log (normalPdf (x + z - t)) ∂Pc`:
    -- `log (normalPdf (x + z - t)) = -(log(2π)/2) - (x - t)^2/2 - (x - t)*z - z^2/2`!
    -- Since `x, t ∈ [u, u + 1]`, `(x - t)^2 ≤ 1`, so `∫ t, (x - t)^2/2 ∂Pc ≤ 1/2`!
    have hPc_mem : ∀ᵐ t ∂Pc, t ∈ Icc u (u + 1) :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    have hPc_int_id : Integrable (fun t => x - t) Pc := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (continuous_const.sub continuous_id).aestronglyMeasurable ?_
      filter_upwards [hPc_mem] with t ht
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
    have hPc_int_sq : Integrable (fun t => (x - t) ^ 2 / 2) Pc := by
      refine Integrable.mono' (integrable_const (1 / 2 : ℝ))
        (((continuous_const.sub continuous_id).pow 2).div_const 2).aestronglyMeasurable ?_
      filter_upwards [hPc_mem] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      have : |x - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
      have : (x - t) ^ 2 ≤ 1 := by rw [← sq_abs (x - t)]; nlinarith [abs_nonneg (x - t)]
      linarith
    have hinner : ∀ z : ℝ, ∫ t, Real.log (normalPdf (x + z - t)) ∂Pc =
        -(Real.log (2 * Real.pi) / 2) - (∫ t, (x - t) ^ 2 / 2 ∂Pc) -
          (∫ t, (x - t) ∂Pc) * z - z ^ 2 / 2 := fun z => by
      have heq : (fun t => Real.log (normalPdf (x + z - t))) =
          fun t => ((-(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2) - (x - t) ^ 2 / 2) -
            (x - t) * z := by
        ext t; rw [log_normalPdf]; ring
      rw [heq, integral_sub (f := fun t => -(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2 - (x - t) ^ 2 / 2)
          (g := fun t => (x - t) * z) ((integrable_const _).sub hPc_int_sq) (hPc_int_id.mul_const z),
        integral_sub (f := fun _ => -(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2)
          (g := fun t => (x - t) ^ 2 / 2) (integrable_const _) hPc_int_sq,
        integral_const, probReal_univ, one_smul, integral_mul_const]
      ring
    simp_rw [hinner] at hpt
    set c₀ := Real.log p - Real.log (2 * Real.pi) / 2 - ∫ t, (x - t) ^ 2 / 2 ∂Pc
    set c₁ := -(∫ t, (x - t) ∂Pc)
    have hint_lhs : Integrable (fun z => c₀ + c₁ * z + (-1 / 2) * z ^ 2) noise :=
      ((integrable_const c₀).add (integrable_noise_id.const_mul c₁)).add
        (integrable_noise_sq.const_mul (-1 / 2))
    have hpt' : ∀ z : ℝ, c₀ + c₁ * z + (-1 / 2) * z ^ 2 ≤ Real.log (dens P (x + z)) := fun z => by
      have := hpt z; simp only [c₀, c₁]; linarith
    have hint_le := integral_mono hint_lhs (log_dens_integrable P x) hpt'
    rw [integral_add (f := fun z => c₀ + c₁ * z) (g := fun z => (-1 / 2) * z ^ 2)
        ((integrable_const c₀).add (integrable_noise_id.const_mul c₁))
        (integrable_noise_sq.const_mul (-1 / 2)),
      integral_add (f := fun _ => c₀) (g := fun z => c₁ * z)
        (integrable_const c₀) (integrable_noise_id.const_mul c₁),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_noise_id,
      integral_const_mul, integral_noise_sq] at hint_le
    have hsq_le : ∫ t, (x - t) ^ 2 / 2 ∂Pc ≤ 1 / 2 := by
      have h1 := integral_mono_ae hPc_int_sq (integrable_const (1 / 2 : ℝ))
        (hPc_mem.mono fun t ht => by
          have : |x - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
          have : (x - t) ^ 2 ≤ 1 := by rw [← sq_abs (x - t)]; nlinarith [abs_nonneg (x - t)]
          linarith)
      simpa using h1
    simp only [c₀, normalEntropy] at hint_le ⊢
    linarith
  have hlogp : Real.log p ≤ 1 / 2 - a - l * u := by
    have : a + l * u ≤ a + l * x := by nlinarith [hx.1]
    linarith
  calc p = Real.exp (Real.log p) := (Real.exp_log hp_pos).symm
    _ ≤ Real.exp (1 / 2 - a - l * u) := Real.exp_le_exp.mpr hlogp

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
