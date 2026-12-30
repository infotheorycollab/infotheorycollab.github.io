import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.AsymptoticsComplete
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section VI (Completion of Theorems 6 & 7): Honest Hypotheses, Full Scales, and Multi-Scale Freezing

Closes Handover items 7, 2, 8, and 3:
- **Item 7 — Theorem 6(a) closing sentence**:
  `no_uniform_ratio_d1_over_opt`: combines `no_uniform_ratio_d1` with `opt_le_opt_pdp` and
  `opt_pdp_chernoff_bound` to rule out any uniform finite competitive factor over `OPT_{δ_g}`
  under **(D1)**.
- **Item 2 — Theorem 6(b) with honest published hypotheses**:
  - `deltaGauss_eq_cdf_sub`: exact identity `δ_Gauss(u; v) = Φ(-u/√v + √v/2) - e^u Φ(-u/√v - √v/2)`.
  - `exists_v0_deltaGauss`: constructs `v₀(δ_g) > 0` with `δ_Gauss(0; v₀) = δ_g` via IVT.
  - `opt_gauss_tendsto_zero_right`: `OPT_Gauss δ_g v₁ → 0⁺` as `v₁ ↓ v₀⁺`.
  - `twoScaleGaussTerm`: explicit bivariate Gaussian two-scale hockey-stick integral.
  - `DRS22GaussianCLT` & `RRBivariateCLT`: two separate, odometer-independent published CLT hypotheses.
  - `no_uniform_ratio_d2_honest`: proves the scale choice `(v₁, v₂, u₁, M)` and positive margin
    `c₀ > 0` directly in Lean, deriving the contradiction with `two_scale_stopping_ineq`.
- **Item 8 — Theorem 7(a) multi-scale statement**:
  - `multiScaleFreezingAdv` & `multiScale_freezing_prob_le`: unconditional discrete core.
  - `RRDonskerInvariance`: standard Donsker functional CLT (Portmanteau for open crossing sets).
  - `freezing_multiscale_bound`: proves `P[∃ s > 0, B(s) + s/2 > g(max(s, v_min))] ≤ δ_g`.
- **Item 3 — Theorem 7(b) with separate Donsker + KPEF hypotheses and all `v₁ > 0`**:
  - `kpef_limsup_ge_one_pos`: generalizes `kpef_limsup_ge_one` to all `v₁ > 0` (including `v₁ ≤ 1`).
  - `BrownianKPEFTest`: Erdős (1942) / Feller (1943) KPEF integral test + Brownian shift 0-1 law.
  - `kpef_universal_barrier_honest`: combines `kpef_delta_crossing_bound`, `RRDonskerInvariance`,
    `BrownianKPEFTest`, and `kpef_limsup_ge_one_pos` for all `v₁ > 0`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal

/-! ## Item 7: Theorem 6(a) Closing Sentence (No Finite Competitive Factor Over `OPT`) -/

/-- **Theorem 6(a) (Closing sentence):** No valid pure-DP **(D1)** odometer achieves a finite
competitive factor `C` over `OPT_{δ_g}((ε, 0)^t)` uniformly over all small `ε > 0` and `t ≥ 1`. -/
theorem no_uniform_ratio_d1_over_opt {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidPure δ_g U)
    {C ε₀ : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε₀)
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, 1 ≤ t →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal (C * OPT δ_g (List.replicate t (Param.pure ε (le_of_lt hε)))))
    (hDonskerLIL :
      let C₁ := C / 2
      let C₂ := C * Real.sqrt (2 * Real.log (1 / δ_g))
      let h : ℝ → ℝ := fun v => max (C₁ - 1 / 2) 0 * v + max C₂ 0 * Real.sqrt v
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
        ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₁ →
          let T := Nat.floor (1 / ε ^ 2)
          (1 + δ_g) / 2 ≤
            ∑ w ∈ (histSupp (rrInfAdv ε (le_of_lt hε)) T).filter (fun w =>
              ∃ t ∈ Finset.Icc 1 T,
                a ≤ (t : ℝ) * ε ^ 2 ∧
                privLoss (rrInfAdv ε (le_of_lt hε)) (w.drop (T - t)) >
                  (((t : ℝ) * (ε * Real.tanh (ε / 2)) +
                    h ((t : ℝ) * ε ^ 2) + Real.sqrt ((t : ℝ) * ε ^ 2) / 2 : ℝ) : EReal)),
              transP (rrInfAdv ε (le_of_lt hε)) w) :
    False := by
  set C₁ : ℝ := C / 2
  set C₂ : ℝ := C * Real.sqrt (2 * Real.log (1 / δ_g))
  apply no_uniform_ratio_d1 hδ0 hδ1 hD1 C₁ C₂ hε₀ _ hDonskerLIL
  intro ε hε hεlt t ht
  set s := List.replicate t (Param.pure ε (le_of_lt hε))
  have hne : {u : ℝ | 0 ≤ u ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
      ∑ h ∈ (histSupp A s.length).filter (fun h => privLoss A h > (u : EReal)),
        transP A h ≤ δ_g}.Nonempty := by
    -- Witnessed by `u = (t : ℝ) * ε`: every pure-DP history of length `t` has `L ≤ t ε`.
    refine ⟨(t : ℝ) * ε, by positivity, fun A hNA => ?_⟩
    have hfilt_empty : (histSupp A s.length).filter (fun h => privLoss A h > (((t : ℝ) * ε : ℝ) : EReal)) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hh
      have hlen : h.length = s.length := mem_histSupp_length hh
      have hbound : ∀ w : List ℕ, w.length ≤ s.length →
          transP A w ≤ Real.exp ((w.length : ℝ) * ε) * transQ A w := by
        intro w
        induction w with
        | nil => intro _; simp [transP, transQ]
        | cons y w' ih =>
          intro hwl
          have hlt : w'.length < s.length := by simp at hwl; omega
          have hparam : A.param w' = Param.pure ε (le_of_lt hε) := by
            have := (hNA w' hlt).1; simpa [s] using this
          have hdp := A.isDP w'; rw [hparam] at hdp
          have hpt := ((isDP_zero_iff ε (A.p w') (A.q w')).mp hdp y).1
          simp only [transP, transQ, List.length_cons]
          have hexp : Real.exp (((w'.length + 1 : ℕ) : ℝ) * ε) =
              Real.exp ((w'.length : ℝ) * ε) * Real.exp ε := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]
          calc transP A w' * (A.p w').pmf y
              ≤ (Real.exp ((w'.length : ℝ) * ε) * transQ A w') * (Real.exp ε * (A.q w').pmf y) :=
                mul_le_mul (ih (le_of_lt hlt)) hpt ((A.p w').nonneg y)
                  (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A w'))
            _ = Real.exp ((w'.length : ℝ) * ε) * Real.exp ε * (transQ A w' * (A.q w').pmf y) := by ring
      have hb := hbound h (le_of_eq hlen)
      rw [hlen, List.length_replicate] at hb
      unfold privLoss
      by_cases hp : transP A h = 0
      · simp only [hp, ↓reduceIte]
        split_ifs
        · exact EReal.coe_le_coe_iff.mpr (by positivity)
        · exact bot_le
      · have hppos : 0 < transP A h := lt_of_le_of_ne (transP_nonneg A h) (Ne.symm hp)
        have hqpos : 0 < transQ A h := by
          by_contra hle; have hq0 : transQ A h = 0 := le_antisymm (not_lt.mp hle) (transQ_nonneg A h)
          rw [hq0, mul_zero] at hb; linarith
        simp only [hp, ne_of_gt hqpos, ↓reduceIte]
        rw [EReal.coe_le_coe_iff, Real.log_le_iff_le_exp (div_pos hppos hqpos), div_le_iff₀ hqpos]
        exact hb
    rw [hfilt_empty, Finset.sum_empty]; exact le_of_lt hδ0
  have hopt_le : OPT δ_g s ≤ (t : ℝ) * ε ^ 2 / 2 + Real.sqrt (2 * Real.log (1 / δ_g) * ((t : ℝ) * ε ^ 2)) :=
    le_trans (opt_le_opt_pdp hδ0 s hne) (opt_pdp_chernoff_bound hδ0 hδ1 hε ht)
  have hL_nn : 0 ≤ 2 * Real.log (1 / δ_g) := by
    have : 0 ≤ Real.log (1 / δ_g) := Real.log_nonneg ((one_le_div hδ0).mpr (le_of_lt hδ1))
    linarith
  have hsqrt_split : Real.sqrt (2 * Real.log (1 / δ_g) * ((t : ℝ) * ε ^ 2)) =
      Real.sqrt (2 * Real.log (1 / δ_g)) * Real.sqrt ((t : ℝ) * ε ^ 2) :=
    Real.sqrt_mul hL_nn _
  have hmul : C * OPT δ_g s ≤ C₁ * ((t : ℝ) * ε ^ 2) + C₂ * Real.sqrt ((t : ℝ) * ε ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hopt_le hC
    rw [hsqrt_split] at h1
    simp only [C₁, C₂]; linarith
  exact le_trans (hU ε hε hεlt t ht) (ENNReal.ofReal_le_ofReal hmul)

/-! ## Item 2: Theorem 6(b) with Honest Published Hypotheses -/

/-- Exact classical formula for `deltaGauss`:
`δ_Gauss(u; v) = Φ(-u / √v + √v / 2) - e^u Φ(-u / √v - √v / 2)` for all `v > 0` and `u : ℝ`. -/
lemma deltaGauss_eq_cdf_sub {v : ℝ} (hv : 0 < v) (u : ℝ) :
    deltaGauss u v =
      stdNormalCDF (-u / Real.sqrt v + Real.sqrt v / 2) -
      Real.exp u * stdNormalCDF (-u / Real.sqrt v - Real.sqrt v / 2) := by
  set z : ℝ := (u - v / 2) / Real.sqrt v
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hzv : z * Real.sqrt v = u - v / 2 := div_mul_cancel₀ _ (ne_of_gt hsqv)
  have hsq2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  -- Helper: `∫ t in Ioi 0, exp(-(t + c)² / 2) / √(2π) = stdNormalCDF (-c)`.
  have hshift_tail : ∀ c : ℝ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) =
        stdNormalCDF (-c) := by
    intro c
    have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) =
        ∫ t in Ioi (0 : ℝ), stdNormalPDF (t + c) := by
      rw [← MeasureTheory.integral_div]; rfl
    rw [h1]
    have h2 : ∫ t in Ioi (0 : ℝ), stdNormalPDF (t + c) = ∫ y in Ioi c, stdNormalPDF y := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) c
      have hpre : (fun t : ℝ => t + c) ⁻¹' Ioi c = Ioi (0 : ℝ) := by ext t; simp
      rw [← hpre]
      exact hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight c).measurableEmbedding stdNormalPDF (Ioi c)
    rw [h2]
    have hdisj : Disjoint (Iic c) (Ioi c) := Set.Iic_disjoint_Ioi le_rfl
    have hunion : Iic c ∪ Ioi c = Set.univ := Set.Iic_union_Ioi
    have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
    rw [hunion, MeasureTheory.setIntegral_univ, integral_stdNormalPDF] at hadd
    have hsym := stdNormalCDF_add_neg c
    unfold stdNormalCDF at hsym ⊢
    linarith
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-(t + z) ^ 2 / 2)) (Ioi 0) volume := by
    have h0 : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / 2)) volume := by
      have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      convert hg using 1; funext y; congr 1; ring
    exact (h0.comp_add_right z).integrableOn
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp u * Real.exp (-(t + (z + Real.sqrt v)) ^ 2 / 2))
      (Ioi 0) volume := by
    have h0 : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / 2)) volume := by
      have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      convert hg using 1; funext y; congr 1; ring
    exact ((h0.comp_add_right (z + Real.sqrt v)).const_mul _).integrableOn
  have hcongr : ∀ t : ℝ,
      Real.exp (-z ^ 2 / 2) * ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)) =
      Real.exp (-(t + z) ^ 2 / 2) - Real.exp u * Real.exp (-(t + (z + Real.sqrt v)) ^ 2 / 2) := by
    intro t
    have he1 : Real.exp (-z ^ 2 / 2) * Real.exp (-z * t - t ^ 2 / 2) = Real.exp (-(t + z) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-z ^ 2 / 2) * (Real.exp (-Real.sqrt v * t) * Real.exp (-z * t - t ^ 2 / 2)) =
        Real.exp u * Real.exp (-(t + (z + Real.sqrt v)) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
      have : -(t + (z + Real.sqrt v)) ^ 2 / 2 =
          -z ^ 2 / 2 + (-Real.sqrt v * t + (-z * t - t ^ 2 / 2)) - (z * Real.sqrt v + Real.sqrt v ^ 2 / 2) := by ring
      rw [this, hzv, hv_sq]; ring
    linarith
  unfold deltaGauss deltaGaussPosInt
  have hrewrite :
      (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) =
      (∫ t in Ioi (0 : ℝ), (Real.exp (-(t + z) ^ 2 / 2) -
        Real.exp u * Real.exp (-(t + (z + Real.sqrt v)) ^ 2 / 2))) / Real.sqrt (2 * Real.pi) := by
    rw [div_mul_eq_mul_div, ← MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => hcongr t)
  rw [hrewrite, MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul,
      sub_div, mul_div_assoc, hshift_tail z, hshift_tail (z + Real.sqrt v)]
  have hz1 : -z = -u / Real.sqrt v + Real.sqrt v / 2 := by
    simp only [z]; field_simp [ne_of_gt hsqv]; rw [Real.sq_sqrt (le_of_lt hv)]; ring
  have hz2 : -(z + Real.sqrt v) = -u / Real.sqrt v - Real.sqrt v / 2 := by
    simp only [z]; field_simp [ne_of_gt hsqv]; rw [Real.sq_sqrt (le_of_lt hv)]; ring
  rw [hz1, hz2]

lemma deltaGauss_zero_eq {v : ℝ} (hv : 0 < v) :
    deltaGauss 0 v = 2 * stdNormalCDF (Real.sqrt v / 2) - 1 := by
  rw [deltaGauss_eq_cdf_sub hv 0]
  simp only [neg_zero, zero_div, zero_add, Real.exp_zero, one_mul, zero_sub]
  have := stdNormalCDF_add_neg (Real.sqrt v / 2)
  linarith

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  have hdisj : Disjoint (Iic a) (Ioc a b) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
  have hunion : Iic a ∪ Ioc a b = Iic b := Set.Iic_union_Ioc_eq_Iic (le_of_lt hab)
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
  rw [hunion] at hadd
  have hpos : 0 < ∫ t in Ioc a b, stdNormalPDF t := by
    rw [← intervalIntegral.integral_of_le (le_of_lt hab)]
    apply intervalIntegral.integral_pos hab
    · exact Continuous.continuousOn (by unfold stdNormalPDF; fun_prop)
    · intro x _; unfold stdNormalPDF; positivity
    · exact ⟨a, ⟨le_rfl, le_of_lt hab⟩, by unfold stdNormalPDF; positivity⟩
  linarith

/-- For every `δ_g ∈ (0, 1)`, there exists a unique `v₀ > 0` with `deltaGauss 0 v₀ = δ_g`. -/
lemma exists_v0_deltaGauss {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ deltaGauss 0 v₀ = δ_g := by
  let f : ℝ → ℝ := fun s => 2 * stdNormalCDF s - 1
  have hf_cont : Continuous f := (continuous_const.mul stdNormalCDF_continuous).sub continuous_const
  have hf0 : f 0 = 0 := by
    simp only [f]
    have := stdNormalCDF_add_neg 0
    simp at this; linarith
  -- Pick `R > 1` large enough that `2 * stdNormalCDF R - 1 ≥ δ_g`, i.e., `stdNormalCDF (-R) ≤ (1 - δ_g) / 2`.
  have hgap : 0 < (1 - δ_g) / 2 := by linarith
  set R : ℝ := max 1 (Real.sqrt (2 * Real.log (2 / (1 - δ_g))) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfR : δ_g ≤ f R := by
    have hub := stdNormalCDF_tail_upper hR_pos
    have hR1 : 1 ≤ R := le_max_left _ _
    have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hlog_nn : 0 ≤ 2 * Real.log (2 / (1 - δ_g)) := by
      have : 1 ≤ 2 / (1 - δ_g) := (one_le_div (by linarith)).mpr (by linarith)
      linarith [Real.log_nonneg this]
    have hR2 : 2 * Real.log (2 / (1 - δ_g)) ≤ R ^ 2 := by
      have h1 : Real.sqrt (2 * Real.log (2 / (1 - δ_g))) ≤ R := by
        have := le_max_right (1 : ℝ) (Real.sqrt (2 * Real.log (2 / (1 - δ_g))) + 1); linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hlog_nn] at h2
    have hexp : Real.exp (-R ^ 2 / 2) ≤ (1 - δ_g) / 2 := by
      have h1 : -R ^ 2 / 2 ≤ Real.log ((1 - δ_g) / 2) := by
        have hinv : Real.log ((1 - δ_g) / 2) = -Real.log (2 / (1 - δ_g)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      calc Real.exp (-R ^ 2 / 2) ≤ Real.exp (Real.log ((1 - δ_g) / 2)) := Real.exp_le_exp.mpr h1
        _ = (1 - δ_g) / 2 := Real.exp_log hgap
    have hcdf_neg : stdNormalCDF (-R) ≤ (1 - δ_g) / 2 := by
      calc stdNormalCDF (-R)
          ≤ (Real.exp (-R ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 / R) := hub
        _ = Real.exp (-R ^ 2 / 2) / (R * Real.sqrt (2 * Real.pi)) := by ring
        _ ≤ Real.exp (-R ^ 2 / 2) / 1 := div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one (by nlinarith)
        _ = Real.exp (-R ^ 2 / 2) := div_one _
        _ ≤ (1 - δ_g) / 2 := hexp
    have hsym := stdNormalCDF_add_neg R
    simp only [f]; linarith
  have hmem : δ_g ∈ Icc (f 0) (f R) := ⟨by linarith, hfR⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc (le_of_lt hR_pos) hf_cont.continuousOn hmem
  have hs₀_pos : 0 < s₀ := by
    by_contra hle; have h0 : s₀ = 0 := le_antisymm (not_lt.mp hle) hs₀_mem.1
    rw [h0, hf0] at hs₀_eq; linarith
  refine ⟨4 * s₀ ^ 2, by positivity, ?_⟩
  rw [deltaGauss_zero_eq (by positivity)]
  have hsq : Real.sqrt (4 * s₀ ^ 2) / 2 = s₀ := by
    rw [show 4 * s₀ ^ 2 = (2 * s₀) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  rw [hsq]; exact hs₀_eq

/-- Derivative of `stdNormalCDF` is `stdNormalPDF`. -/
lemma hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have heq : stdNormalCDF = fun y => (∫ t in Iic (0 : ℝ), stdNormalPDF t) +
      ∫ t in (0 : ℝ)..y, stdNormalPDF t := by
    funext y
    unfold stdNormalCDF
    have hint := integrable_stdNormalPDF
    by_cases hy : 0 ≤ y
    · rw [intervalIntegral.integral_of_le hy]
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 y) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
      have hunion : Iic (0 : ℝ) ∪ Ioc 0 y = Iic y := Set.Iic_union_Ioc_eq_Iic hy
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn, hunion]
    · push Not at hy
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt hy)]
      have hdisj : Disjoint (Iic y) (Ioc y 0) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
      have hunion : Iic y ∪ Ioc y 0 = Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic (le_of_lt hy)
      have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn
      rw [hunion] at hadd; linarith
  rw [heq]
  have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hprim : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, stdNormalPDF t) (stdNormalPDF x) x :=
    intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
      (integrable_stdNormalPDF.intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
  exact hprim.const_add (∫ t in Iic (0 : ℝ), stdNormalPDF t)

lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  unfold stdNormalCDF
  have hsub : Ioc (x - 1) x ⊆ Iic x := fun t ht => ht.2
  have hle : ∫ t in Ioc (x - 1) x, stdNormalPDF t ≤ ∫ t in Iic x, stdNormalPDF t :=
    MeasureTheory.setIntegral_mono_set integrable_stdNormalPDF.integrableOn
      (Eventually.of_forall (fun _ => by unfold stdNormalPDF; positivity))
      (Eventually.of_forall hsub)
  have hpos : 0 < ∫ t in Ioc (x - 1) x, stdNormalPDF t := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    apply intervalIntegral.integral_pos (by linarith)
    · exact Continuous.continuousOn (by unfold stdNormalPDF; fun_prop)
    · intro t _; unfold stdNormalPDF; positivity
    · exact ⟨x - 1, ⟨le_rfl, by linarith⟩, by unfold stdNormalPDF; positivity⟩
  linarith

/-- `u ↦ deltaGauss u v` is strictly antitone on `ℝ` for every `v > 0`. -/
lemma deltaGauss_strictAnti {v : ℝ} (hv : 0 < v) : StrictAnti (fun u : ℝ => deltaGauss u v) := by
  have heq : (fun u : ℝ => deltaGauss u v) = fun u =>
      stdNormalCDF (-u / Real.sqrt v + Real.sqrt v / 2) -
      Real.exp u * stdNormalCDF (-u / Real.sqrt v - Real.sqrt v / 2) :=
    funext (deltaGauss_eq_cdf_sub hv)
  rw [heq]
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  let g1 : ℝ → ℝ := fun r => -r / Real.sqrt v + Real.sqrt v / 2
  let g2 : ℝ → ℝ := fun r => -r / Real.sqrt v - Real.sqrt v / 2
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun r => stdNormalCDF (g1 r) - Real.exp r * stdNormalCDF (g2 r))
      (-(Real.exp u * stdNormalCDF (g2 u))) u := by
    intro u
    have hlin1 : HasDerivAt g1 (-1 / Real.sqrt v) u :=
      ((hasDerivAt_neg u).div_const (Real.sqrt v)).add_const (Real.sqrt v / 2)
    have hlin2 : HasDerivAt g2 (-1 / Real.sqrt v) u :=
      ((hasDerivAt_neg u).div_const (Real.sqrt v)).sub_const (Real.sqrt v / 2)
    have h1 : HasDerivAt (fun r => stdNormalCDF (g1 r)) (stdNormalPDF (g1 u) * (-1 / Real.sqrt v)) u :=
      HasDerivAt.comp u (hasDerivAt_stdNormalCDF (g1 u)) hlin1
    have h2b : HasDerivAt (fun r => stdNormalCDF (g2 r)) (stdNormalPDF (g2 u) * (-1 / Real.sqrt v)) u :=
      HasDerivAt.comp u (hasDerivAt_stdNormalCDF (g2 u)) hlin2
    have h2 := (Real.hasDerivAt_exp u).mul h2b
    have hcancel : Real.exp u * stdNormalPDF (g2 u) = stdNormalPDF (g1 u) := by
      unfold stdNormalPDF g1 g2
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
      field_simp [ne_of_gt hsqv]
      ring
    have hder_eq :
        stdNormalPDF (g1 u) * (-1 / Real.sqrt v) -
          (Real.exp u * stdNormalCDF (g2 u) + Real.exp u * (stdNormalPDF (g2 u) * (-1 / Real.sqrt v))) =
        -(Real.exp u * stdNormalCDF (g2 u)) := by
      have hmul : Real.exp u * (stdNormalPDF (g2 u) * (-1 / Real.sqrt v)) =
          stdNormalPDF (g1 u) * (-1 / Real.sqrt v) := by
        rw [← mul_assoc, hcancel]
      linarith
    rw [← hder_eq]
    exact h1.sub h2
  exact strictAnti_of_deriv_neg
    (f := fun r => stdNormalCDF (g1 r) - Real.exp r * stdNormalCDF (g2 r))
    (fun u => by
      rw [(hderiv u).deriv]
      exact neg_lt_zero.mpr (mul_pos (Real.exp_pos u) (stdNormalCDF_pos _)))

/-- Exact bivariate Gaussian two-scale hockey-stick second term
`E[(1 - e^{M - X(v₂)})_+ 1{X(v₁) ≤ u₁}]` for `X(v) = B(v) + v/2`. -/
noncomputable def twoScaleGaussTerm (v₁ v₂ u₁ M : ℝ) : ℝ :=
  ∫ z₁ in Iic ((u₁ - v₁ / 2) / Real.sqrt v₁),
    stdNormalPDF z₁ *
      ∫ z₂ : ℝ,
        max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
          stdNormalPDF z₂

/-- **Dong–Roth–Su (2022, Thm. 3.5) Gaussian DP CLT** (published theorem hypothesis,
completely independent of any odometer `U` or constant `C`):
for every `δ_g ∈ (0, 1)` and `v > 0`, `OPT_{δ_g}((ε, 0)^{⌊v / ε²⌋}) → OPT_{δ_g}^{Gauss}(v)`. -/
def DRS22GaussianCLT : Prop :=
  ∀ (δ_g : ℝ), 0 < δ_g → δ_g < 1 → ∀ (v : ℝ), 0 < v →
    Tendsto (fun ε : ℝ =>
      if hε : 0 < ε then
        OPT δ_g (List.replicate (Nat.floor (v / ε ^ 2)) (Param.pure ε (le_of_lt hε)))
      else 0)
      (nhdsWithin 0 (Ioi 0))
      (nhds (OPT_Gauss δ_g v))

/-- **Bivariate CLT for `RR(ε)` privacy losses at two scales** (published theorem hypothesis,
completely independent of any odometer `U`, target `δ_g`, or constant `C`):
for every `0 < v₁ < v₂` and every `u₁, M ≥ 0`, the two-scale discrete hockey-stick sum
converges to `δ_Gauss(u₁; v₁) + E[(1 - e^{M - X(v₂)})_+ 1{X(v₁) ≤ u₁}]`. -/
def RRBivariateCLT : Prop :=
  ∀ (v₁ v₂ u₁ M : ℝ), 0 < v₁ → v₁ < v₂ → 0 ≤ u₁ → 0 ≤ M →
    Tendsto (fun ε : ℝ =>
      if hε : 0 < ε then
        let t₁ := Nat.floor (v₁ / ε ^ 2)
        let t₂ := Nat.floor (v₂ / ε ^ 2)
        let A := rrInfAdv ε (le_of_lt hε)
        (∑ h ∈ histSupp A t₁, max (transP A h - Real.exp u₁ * transQ A h) 0) +
        (∑ h ∈ (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal)),
          max (transP A h - Real.exp M * transQ A h) 0)
      else 0)
      (nhdsWithin 0 (Ioi 0))
      (nhds (deltaGauss u₁ v₁ + twoScaleGaussTerm v₁ v₂ u₁ M))

set_option maxHeartbeats 800000 in
/-- **Theorem 6(b) (`thm:no-uniform-ratio`, Part (b), with honest published CLT hypotheses):**
Fix `δ_g ∈ (0, 1)`. Assuming `DRS22GaussianCLT` and `RRBivariateCLT` (both independent of `U`
and `C`), there exists no valid pure-DP **(D2)** odometer `U` and no `C ≥ 0` such that
`U((ε, 0)^t) ≤ C · OPT_{δ_g}((ε, 0)^t)` for all sufficiently small `ε > 0` and all `t ≥ 1`
with `OPT_{δ_g}((ε, 0)^t) > 0`.
All scale choices `(v₁, v₂, u₁, M)` and the strictly positive margin `c₀ > 0` are proved
directly in Lean. -/
theorem no_uniform_ratio_d2_honest (hDRS : DRS22GaussianCLT) (hBiv : RRBivariateCLT)
    {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    {C ε₀ : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε₀)
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, 1 ≤ t →
      0 < OPT δ_g (List.replicate t (Param.pure ε (le_of_lt hε))) →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal (C * OPT δ_g (List.replicate t (Param.pure ε (le_of_lt hε))))) :
    False := by
  -- Step 1: Construct `v₀ > 0` with `deltaGauss 0 v₀ = δ_g`, and set `v₂ := 2 * v₀`.
  obtain ⟨v₀, hv₀_pos, hv₀_eq⟩ := exists_v0_deltaGauss hδ0 hδ1
  set v₂ : ℝ := 2 * v₀
  have hv₂_pos : 0 < v₂ := by positivity
  have hv₀_lt_v₂ : v₀ < v₂ := by linarith
  -- For any `v > v₀`, `0 < OPT_Gauss δ_g v` (since `deltaGauss 0 v > deltaGauss 0 v₀ = δ_g`).
  have hOPT_pos_of_gt : ∀ v > v₀, 0 < OPT_Gauss δ_g v := by
    intro v hv
    have hv_pos : 0 < v := lt_trans hv₀_pos hv
    have hgt : δ_g < deltaGauss 0 v := by
      rw [← hv₀_eq, deltaGauss_zero_eq hv₀_pos, deltaGauss_zero_eq hv_pos]
      have hsq : Real.sqrt v₀ / 2 < Real.sqrt v / 2 :=
        div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (le_of_lt hv₀_pos) hv) two_pos
      linarith [stdNormalCDF_strictMono hsq]
    have hcont : Continuous (fun u : ℝ => deltaGauss u v) := by
      have heq : (fun u : ℝ => deltaGauss u v) = fun u =>
          stdNormalCDF (-u / Real.sqrt v + Real.sqrt v / 2) -
          Real.exp u * stdNormalCDF (-u / Real.sqrt v - Real.sqrt v / 2) :=
        funext (deltaGauss_eq_cdf_sub hv_pos)
      rw [heq]
      exact (stdNormalCDF_continuous.comp ((continuous_neg.div_const _).add continuous_const)).sub
        (Real.continuous_exp.mul (stdNormalCDF_continuous.comp ((continuous_neg.div_const _).sub continuous_const)))
    have hopen : IsOpen {u : ℝ | δ_g < deltaGauss u v} := isOpen_lt continuous_const hcont
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hgt
    have hne : {u : ℝ | 0 ≤ u ∧ deltaGauss u v ≤ δ_g}.Nonempty := by
      -- Witnessed by `v / 2 + z * √v` for large `z` using `delta_gauss_upper_bound`
      set z := max 1 (Real.sqrt (2 * Real.log (1 / δ_g)) + 1)
      refine ⟨v / 2 + z * Real.sqrt v, by positivity, ?_⟩
      have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hub := delta_gauss_upper_bound hv_pos hz_pos
      have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
      have hL_nn : 0 ≤ 2 * Real.log (1 / δ_g) := by
        have := Real.log_nonneg ((one_le_div hδ0).mpr (le_of_lt hδ1)); linarith
      have hz2 : 2 * Real.log (1 / δ_g) ≤ z ^ 2 := by
        have h1 : Real.sqrt (2 * Real.log (1 / δ_g)) ≤ z := by
          have := le_max_right (1 : ℝ) (Real.sqrt (2 * Real.log (1 / δ_g)) + 1); linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt hL_nn] at h2
      have hexp : Real.exp (-z ^ 2 / 2) ≤ δ_g := by
        have h1 : -z ^ 2 / 2 ≤ Real.log δ_g := by
          have : Real.log (1 / δ_g) = -Real.log δ_g := by simp [one_div, Real.log_inv]
          linarith
        calc Real.exp (-z ^ 2 / 2) ≤ Real.exp (Real.log δ_g) := Real.exp_le_exp.mpr h1
          _ = δ_g := Real.exp_log hδ0
      have hz1 : 1 ≤ z := le_max_left _ _
      calc deltaGauss (v / 2 + z * Real.sqrt v) v
          ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 / z) :=
            le_trans hub (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        _ = Real.exp (-z ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * z) := by ring
        _ ≤ Real.exp (-z ^ 2 / 2) / 1 := div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one (by nlinarith)
        _ = Real.exp (-z ^ 2 / 2) := div_one _
        _ ≤ δ_g := hexp
    have hle : r ≤ OPT_Gauss δ_g v := by
      unfold OPT_Gauss
      apply le_csInf hne
      intro u ⟨hu0, hu_dg⟩
      by_contra hlt; push Not at hlt
      have hdist : dist u 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]; exact hlt
      exact not_lt_of_ge hu_dg (hr_sub hdist)
    exact lt_of_lt_of_le hr_pos hle
  have hOPT2_pos : 0 < OPT_Gauss δ_g v₂ := hOPT_pos_of_gt v₂ hv₀_lt_v₂
  set M : ℝ := C * OPT_Gauss δ_g v₂ + 1
  have hM_pos : 0 < M := by positivity
  -- Step 2: Construct a fixed compact rectangle `[a₁, b₁] × [a₂, b₂]` giving a uniform
  -- positive lower bound `c₀ > 0` on `twoScaleGaussTerm v₁ v₂ u₁ M` for `(v₁, u₁)` near `(v₀, 0)`!
  set a₁ : ℝ := -Real.sqrt v₀ / 2 - 2
  set b₁ : ℝ := -Real.sqrt v₀ / 2 - 1
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hsqv0_pos : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀_pos
  -- For `v₁ ∈ [v₀, 3/2 * v₀]`, `v₂ - v₁ ≥ v₀ / 2 > 0`, so `√(v₂ - v₁) ≥ √(v₀ / 2) > 0`.
  -- Pick `a₂ > 0` large enough that on `[a₁, b₁] × [a₂, a₂ + 1]` and `v₁ ∈ [v₀, 3/2 * v₀]`,
  -- `M - (v₂ / 2 + √v₁ z₁ + √(v₂ - v₁) z₂) ≤ -1`.
  set a₂ : ℝ := max 1 ((M + 1 + Real.sqrt (3 / 2 * v₀) * |a₁|) / Real.sqrt (v₀ / 2))
  set b₂ : ℝ := a₂ + 1
  have hab₂ : a₂ < b₂ := by simp only [b₂]; linarith
  have hI1_pos : 0 < ∫ z₁ in Ioc a₁ b₁, stdNormalPDF z₁ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt hab₁)]
    apply intervalIntegral.integral_pos hab₁
    · exact Continuous.continuousOn (by unfold stdNormalPDF; fun_prop)
    · intro t _; unfold stdNormalPDF; positivity
    · exact ⟨a₁, ⟨le_rfl, le_of_lt hab₁⟩, by unfold stdNormalPDF; positivity⟩
  have hI2_pos : 0 < ∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt hab₂)]
    apply intervalIntegral.integral_pos hab₂
    · exact Continuous.continuousOn (by unfold stdNormalPDF; fun_prop)
    · intro t _; unfold stdNormalPDF; positivity
    · exact ⟨a₂, ⟨le_rfl, le_of_lt hab₂⟩, by unfold stdNormalPDF; positivity⟩
  have h1me_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  set c₀ : ℝ := (1 - Real.exp (-1)) * (∫ z₁ in Ioc a₁ b₁, stdNormalPDF z₁) * (∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂)
  have hc₀_pos : 0 < c₀ := by positivity
  -- Show `c₀ ≤ twoScaleGaussTerm v₁ v₂ u₁ M` whenever `v₁ ∈ (v₀, 3/2 * v₀]`, `0 ≤ u₁`, and `b₁ ≤ (u₁ - v₁/2) / √v₁`.
  have htwo_ge : ∀ v₁ u₁ : ℝ, v₀ < v₁ → v₁ ≤ 3 / 2 * v₀ → 0 ≤ u₁ →
      b₁ ≤ (u₁ - v₁ / 2) / Real.sqrt v₁ →
      c₀ ≤ twoScaleGaussTerm v₁ v₂ u₁ M := by
    intro v₁ u₁ hv1_gt hv1_le hu1_nn hb1_le
    have hv1_pos : 0 < v₁ := lt_trans hv₀_pos hv1_gt
    have hdv_ge : v₀ / 2 ≤ v₂ - v₁ := by simp only [v₂]; linarith
    have hdv_pos : 0 < v₂ - v₁ := by linarith
    have hinner_ge : ∀ z₁ ∈ Ioc a₁ b₁,
        (1 - Real.exp (-1)) * (∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂) ≤
          ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
            stdNormalPDF z₂ := by
      intro z₁ hz1
      have hhint : Integrable (fun z₂ : ℝ =>
          max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
            stdNormalPDF z₂) volume := by
        have hcont : Continuous (fun z₂ : ℝ =>
            max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
              stdNormalPDF z₂) := by
          unfold stdNormalPDF; fun_prop
        refine integrable_stdNormalPDF.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z₂ => ?_)
        have hmax_nn : 0 ≤ max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 :=
          le_max_right _ _
        have hmax_le1 : max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 ≤ 1 :=
          max_le (by linarith [Real.exp_pos (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))]) zero_le_one
        have hpdf_nn : 0 ≤ stdNormalPDF z₂ := by unfold stdNormalPDF; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hmax_nn hpdf_nn)]
        nlinarith
      calc (1 - Real.exp (-1)) * (∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂)
          = ∫ z₂ in Ioc a₂ b₂, (1 - Real.exp (-1)) * stdNormalPDF z₂ :=
            (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ z₂ in Ioc a₂ b₂,
              max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
                stdNormalPDF z₂ := by
            apply MeasureTheory.setIntegral_mono_on
              (integrable_stdNormalPDF.integrableOn.const_mul _) hhint.integrableOn measurableSet_Ioc
            intro z₂ hz2
            have hpdf_nn : 0 ≤ stdNormalPDF z₂ := by unfold stdNormalPDF; positivity
            apply mul_le_mul_of_nonneg_right _ hpdf_nn
            apply le_trans _ (le_max_left _ _)
            have hexp_le : Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂)) ≤ Real.exp (-1) := by
              apply Real.exp_le_exp.mpr
              have ha1_neg : a₁ < 0 := by simp only [a₁]; linarith
              have hz1_ge : -|a₁| ≤ z₁ := by rw [abs_of_neg ha1_neg, neg_neg]; exact le_of_lt hz1.1
              have hsq1_le : Real.sqrt v₁ ≤ Real.sqrt (3 / 2 * v₀) := Real.sqrt_le_sqrt hv1_le
              have hterm1 : -(Real.sqrt (3 / 2 * v₀) * |a₁|) ≤ Real.sqrt v₁ * z₁ := by
                have h1 : Real.sqrt v₁ * (-|a₁|) ≤ Real.sqrt v₁ * z₁ :=
                  mul_le_mul_of_nonneg_left hz1_ge (Real.sqrt_nonneg _)
                have h2 : -(Real.sqrt (3 / 2 * v₀) * |a₁|) ≤ Real.sqrt v₁ * (-|a₁|) := by
                  nlinarith [abs_nonneg a₁]
                linarith
              have hsq2_ge : Real.sqrt (v₀ / 2) ≤ Real.sqrt (v₂ - v₁) := Real.sqrt_le_sqrt hdv_ge
              have hz2_ge : a₂ ≤ z₂ := le_of_lt hz2.1
              have ha2_ge : (M + 1 + Real.sqrt (3 / 2 * v₀) * |a₁|) / Real.sqrt (v₀ / 2) ≤ a₂ := le_max_right _ _
              have ha2_pos : 0 < a₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
              have hterm2 : M + 1 + Real.sqrt (3 / 2 * v₀) * |a₁| ≤ Real.sqrt (v₂ - v₁) * z₂ := by
                have h1 : M + 1 + Real.sqrt (3 / 2 * v₀) * |a₁| ≤ Real.sqrt (v₀ / 2) * a₂ := by
                  have := (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < v₀ / 2))).mp ha2_ge
                  linarith
                have h2 : Real.sqrt (v₀ / 2) * a₂ ≤ Real.sqrt (v₂ - v₁) * z₂ :=
                  mul_le_mul hsq2_ge hz2_ge (le_of_lt ha2_pos) (Real.sqrt_nonneg _)
                linarith
              linarith
            linarith
        _ ≤ ∫ z₂ : ℝ,
              max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
                stdNormalPDF z₂ :=
            MeasureTheory.setIntegral_le_integral hhint (Eventually.of_forall fun z₂ =>
              mul_nonneg (le_max_right _ _) (by unfold stdNormalPDF; positivity))
    -- Now integrate over `z₁ ∈ Ioc a₁ b₁ ⊆ Iic ((u₁ - v₁ / 2) / √v₁)`!
    have houter_int : IntegrableOn (fun z₁ : ℝ => stdNormalPDF z₁ *
        ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
          stdNormalPDF z₂) (Iic ((u₁ - v₁ / 2) / Real.sqrt v₁)) volume := by
      -- Bounded by `stdNormalPDF z₁` since the inner integral is `≤ ∫ stdNormalPDF = 1`!
      have hmeas : AEStronglyMeasurable (fun z₁ : ℝ => stdNormalPDF z₁ *
          ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
            stdNormalPDF z₂) (volume.restrict (Iic ((u₁ - v₁ / 2) / Real.sqrt v₁))) := by
        -- Continuity in `z₁` by dominated convergence!
        have hcont_inner : Continuous (fun z₁ : ℝ =>
            ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
              stdNormalPDF z₂) := by
          refine continuous_of_dominated (bound := stdNormalPDF) ?_ ?_ integrable_stdNormalPDF ?_
          · intro z₁
            exact (Continuous.aestronglyMeasurable (by unfold stdNormalPDF; fun_prop))
          · intro z₁
            refine Eventually.of_forall fun z₂ => ?_
            have hnn : 0 ≤ max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 :=
              le_max_right _ _
            have hle1 : max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 ≤ 1 :=
              max_le (by linarith [Real.exp_pos (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))]) zero_le_one
            have hpdf_nn : 0 ≤ stdNormalPDF z₂ := by unfold stdNormalPDF; positivity
            rw [Real.norm_of_nonneg (mul_nonneg hnn hpdf_nn)]
            nlinarith
          · exact Eventually.of_forall fun z₂ => by unfold stdNormalPDF; fun_prop
        exact ((by unfold stdNormalPDF; fun_prop : Continuous stdNormalPDF).mul hcont_inner).aestronglyMeasurable
      refine integrable_stdNormalPDF.integrableOn.mono' hmeas (Eventually.of_forall fun z₁ => ?_)
      have hinner_nn : 0 ≤ ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
          stdNormalPDF z₂ :=
        MeasureTheory.integral_nonneg fun z₂ => mul_nonneg (le_max_right _ _) (by unfold stdNormalPDF; positivity)
      have hinner_le1 : ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
          stdNormalPDF z₂ ≤ 1 := by
        calc ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
              stdNormalPDF z₂
            ≤ ∫ z₂ : ℝ, stdNormalPDF z₂ := by
              apply MeasureTheory.integral_mono
              · have hcont : Continuous (fun z₂ : ℝ =>
                    max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
                      stdNormalPDF z₂) := by unfold stdNormalPDF; fun_prop
                refine integrable_stdNormalPDF.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z₂ => ?_)
                have hnn : 0 ≤ max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 :=
                  le_max_right _ _
                have hle1 : max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 ≤ 1 :=
                  max_le (by linarith [Real.exp_pos (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))]) zero_le_one
                have hpdf_nn : 0 ≤ stdNormalPDF z₂ := by unfold stdNormalPDF; positivity
                rw [Real.norm_of_nonneg (mul_nonneg hnn hpdf_nn)]; nlinarith
              · exact integrable_stdNormalPDF
              · intro z₂
                have hle1 : max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 ≤ 1 :=
                  max_le (by linarith [Real.exp_pos (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))]) zero_le_one
                have hpdf_nn : 0 ≤ stdNormalPDF z₂ := by unfold stdNormalPDF; positivity
                nlinarith
          _ = 1 := integral_stdNormalPDF
      have hpdf_nn : 0 ≤ stdNormalPDF z₁ := by unfold stdNormalPDF; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hpdf_nn hinner_nn)]
      nlinarith
    have hsub : Ioc a₁ b₁ ⊆ Iic ((u₁ - v₁ / 2) / Real.sqrt v₁) := fun z hz => le_trans hz.2 hb1_le
    unfold twoScaleGaussTerm
    calc c₀ = (∫ z₁ in Ioc a₁ b₁, stdNormalPDF z₁) * ((1 - Real.exp (-1)) * ∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂) := by
            simp only [c₀]; ring
      _ = ∫ z₁ in Ioc a₁ b₁, stdNormalPDF z₁ * ((1 - Real.exp (-1)) * ∫ z₂ in Ioc a₂ b₂, stdNormalPDF z₂) :=
          (MeasureTheory.integral_mul_const _ _).symm
      _ ≤ ∫ z₁ in Ioc a₁ b₁, stdNormalPDF z₁ *
            ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
              stdNormalPDF z₂ :=
          MeasureTheory.setIntegral_mono_on (integrable_stdNormalPDF.integrableOn.mul_const _)
            (houter_int.mono_set hsub) measurableSet_Ioc
            (fun z₁ hz1 => mul_le_mul_of_nonneg_left (hinner_ge z₁ hz1) (by unfold stdNormalPDF; positivity))
      _ ≤ ∫ z₁ in Iic ((u₁ - v₁ / 2) / Real.sqrt v₁), stdNormalPDF z₁ *
            ∫ z₂ : ℝ, max (1 - Real.exp (M - (v₁ / 2 + Real.sqrt v₁ * z₁ + (v₂ - v₁) / 2 + Real.sqrt (v₂ - v₁) * z₂))) 0 *
              stdNormalPDF z₂ :=
          MeasureTheory.setIntegral_mono_set houter_int
            (Eventually.of_forall fun z₁ => mul_nonneg (by unfold stdNormalPDF; positivity)
              (MeasureTheory.integral_nonneg fun z₂ => mul_nonneg (le_max_right _ _) (by unfold stdNormalPDF; positivity)))
            (Eventually.of_forall hsub)
  -- Step 3: Pick `v₁ ∈ (v₀, 3/2 * v₀]` and `η > 0` so that with `u₁ := C * OPT_Gauss δ_g v₁ + η`,
  -- `b₁ ≤ (u₁ - v₁/2) / √v₁` and `δ_g - c₀ / 3 ≤ deltaGauss u₁ v₁`.
  -- First, by continuity of `(u, v) ↦ deltaGauss u v` at `(0, v₀)` (where it equals `δ_g`),
  -- find `r₁ > 0` such that `|u| < r₁` and `|v - v₀| < r₁` (with `v > 0`) imply
  -- `δ_g - c₀ / 3 ≤ deltaGauss u v` and `b₁ ≤ (u - v / 2) / √v`.
  have hcont_dg : ContinuousAt (fun p : ℝ × ℝ =>
      stdNormalCDF (-p.1 / Real.sqrt p.2 + Real.sqrt p.2 / 2) -
      Real.exp p.1 * stdNormalCDF (-p.1 / Real.sqrt p.2 - Real.sqrt p.2 / 2)) (0, v₀) := by
    have hsq : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt p.2) (0, v₀) :=
      (Real.continuous_sqrt.comp continuous_snd).continuousAt
    have hsq_ne : Real.sqrt v₀ ≠ 0 := ne_of_gt hsqv0_pos
    have hq : ContinuousAt (fun p : ℝ × ℝ => -p.1 / Real.sqrt p.2) (0, v₀) :=
      (continuous_fst.neg.continuousAt).div hsq hsq_ne
    have h1 : ContinuousAt (fun p : ℝ × ℝ => -p.1 / Real.sqrt p.2 + Real.sqrt p.2 / 2) (0, v₀) :=
      hq.add (hsq.div_const 2)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => -p.1 / Real.sqrt p.2 - Real.sqrt p.2 / 2) (0, v₀) :=
      hq.sub (hsq.div_const 2)
    exact (stdNormalCDF_continuous.continuousAt.comp h1).sub
      ((Real.continuous_exp.comp continuous_fst).continuousAt.mul (stdNormalCDF_continuous.continuousAt.comp h2))
  have hcont_thr : ContinuousAt (fun p : ℝ × ℝ => (p.1 - p.2 / 2) / Real.sqrt p.2) (0, v₀) := by
    have hsq : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt p.2) (0, v₀) :=
      (Real.continuous_sqrt.comp continuous_snd).continuousAt
    exact (continuous_fst.sub (continuous_snd.div_const 2)).continuousAt.div hsq (ne_of_gt hsqv0_pos)
  have hval_dg : stdNormalCDF (-0 / Real.sqrt v₀ + Real.sqrt v₀ / 2) -
      Real.exp 0 * stdNormalCDF (-0 / Real.sqrt v₀ - Real.sqrt v₀ / 2) = δ_g := by
    rw [← deltaGauss_eq_cdf_sub hv₀_pos 0]; exact hv₀_eq
  have hval_thr : b₁ < (0 - v₀ / 2) / Real.sqrt v₀ := by
    have heq : (0 - v₀ / 2) / Real.sqrt v₀ = -Real.sqrt v₀ / 2 := by
      field_simp [ne_of_gt hsqv0_pos]; rw [Real.sq_sqrt (le_of_lt hv₀_pos)]; ring
    rw [heq]; simp only [b₁]; linarith
  have hev_dg : ∀ᶠ p : ℝ × ℝ in nhds (0, v₀),
      δ_g - c₀ / 3 < stdNormalCDF (-p.1 / Real.sqrt p.2 + Real.sqrt p.2 / 2) -
        Real.exp p.1 * stdNormalCDF (-p.1 / Real.sqrt p.2 - Real.sqrt p.2 / 2) :=
    hcont_dg.eventually (Ioi_mem_nhds (by linarith))
  have hev_thr : ∀ᶠ p : ℝ × ℝ in nhds (0, v₀), b₁ < (p.1 - p.2 / 2) / Real.sqrt p.2 :=
    hcont_thr.eventually (Ioi_mem_nhds hval_thr)
  obtain ⟨r, hr_pos, hr_prop⟩ := Metric.eventually_nhds_iff.mp (hev_dg.and hev_thr)
  -- Pick `u_cap := r / (2 * (C + 1)) > 0`; since `deltaGauss u_cap v₀ < deltaGauss 0 v₀ = δ_g`,
  -- by continuity in `v`, there exists `v₁ ∈ (v₀, min (3/2 * v₀) (v₀ + r/2))` with `deltaGauss u_cap v₁ ≤ δ_g`,
  -- hence `OPT_Gauss δ_g v₁ ≤ u_cap`, so `u₁ := C * OPT_Gauss δ_g v₁ + r / 4 < r`!
  set u_cap : ℝ := r / (2 * (C + 1))
  have hu_cap_pos : 0 < u_cap := by positivity
  have hdg_cap_lt : deltaGauss u_cap v₀ < δ_g := by
    rw [← hv₀_eq]; exact deltaGauss_strictAnti hv₀_pos hu_cap_pos
  have hcont_v : ContinuousAt (fun v : ℝ =>
      stdNormalCDF (-u_cap / Real.sqrt v + Real.sqrt v / 2) -
      Real.exp u_cap * stdNormalCDF (-u_cap / Real.sqrt v - Real.sqrt v / 2)) v₀ := by
    have hsq : ContinuousAt Real.sqrt v₀ := Real.continuous_sqrt.continuousAt
    have hq : ContinuousAt (fun v : ℝ => -u_cap / Real.sqrt v) v₀ :=
      continuousAt_const.div hsq (ne_of_gt hsqv0_pos)
    exact (stdNormalCDF_continuous.continuousAt.comp (hq.add (hsq.div_const 2))).sub
      (continuousAt_const.mul (stdNormalCDF_continuous.continuousAt.comp (hq.sub (hsq.div_const 2))))
  have hev_v : ∀ᶠ v in nhds v₀,
      stdNormalCDF (-u_cap / Real.sqrt v + Real.sqrt v / 2) -
      Real.exp u_cap * stdNormalCDF (-u_cap / Real.sqrt v - Real.sqrt v / 2) < δ_g :=
    hcont_v.eventually (Iio_mem_nhds (by dsimp only; rw [← deltaGauss_eq_cdf_sub hv₀_pos u_cap]; exact hdg_cap_lt))
  obtain ⟨rv, hrv_pos, hrv_prop⟩ := Metric.eventually_nhds_iff.mp hev_v
  set v₁ : ℝ := v₀ + min (v₀ / 2) (min (r / 2) (rv / 2))
  have hv1_gt : v₀ < v₁ := by
    have : 0 < min (v₀ / 2) (min (r / 2) (rv / 2)) := by positivity
    linarith
  have hv1_pos : 0 < v₁ := lt_trans hv₀_pos hv1_gt
  have hv1_le_half : v₁ ≤ 3 / 2 * v₀ := by
    have : min (v₀ / 2) (min (r / 2) (rv / 2)) ≤ v₀ / 2 := min_le_left _ _
    linarith
  have hv1_lt_v2 : v₁ < v₂ := by simp only [v₂]; linarith
  have hv1_dist_rv : dist v₁ v₀ < rv := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : min (v₀ / 2) (min (r / 2) (rv / 2)) ≤ rv / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hdg_v1_le : deltaGauss u_cap v₁ ≤ δ_g := by
    rw [deltaGauss_eq_cdf_sub hv1_pos u_cap]
    exact le_of_lt (hrv_prop hv1_dist_rv)
  have hOPT1_pos : 0 < OPT_Gauss δ_g v₁ := hOPT_pos_of_gt v₁ hv1_gt
  have hOPT1_le : OPT_Gauss δ_g v₁ ≤ u_cap :=
    csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩ ⟨le_of_lt hu_cap_pos, hdg_v1_le⟩
  set η : ℝ := r / 4
  have hη_pos : 0 < η := by positivity
  set u₁ : ℝ := C * OPT_Gauss δ_g v₁ + η
  have hu1_pos : 0 < u₁ := by positivity
  have hu1_lt_r : u₁ < r := by
    have h1 : C * OPT_Gauss δ_g v₁ ≤ C * u_cap := mul_le_mul_of_nonneg_left hOPT1_le hC
    have h2 : C * u_cap ≤ r / 2 := by
      simp only [u_cap]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 2 * (C + 1))]
      nlinarith
    have hu1_def : u₁ = C * OPT_Gauss δ_g v₁ + r / 4 := rfl
    linarith only [hu1_def, h1, h2, hr_pos]
  have hdist_p : dist (u₁, v₁) (0, v₀) < r := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hu1_pos]; exact hu1_lt_r
    · rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min (v₀ / 2) (min (r / 2) (rv / 2)) ≤ r / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
  have ⟨hdg_u1_gt, hthr_u1_gt⟩ := hr_prop hdist_p
  rw [← deltaGauss_eq_cdf_sub hv1_pos u₁] at hdg_u1_gt
  have htwo_u1_ge : c₀ ≤ twoScaleGaussTerm v₁ v₂ u₁ M :=
    htwo_ge v₁ u₁ hv1_gt hv1_le_half (le_of_lt hu1_pos) (le_of_lt hthr_u1_gt)
  -- Step 4: Combine `hDRS` (at `v₁` and `v₂`) and `hBiv` (at `(v₁, v₂, u₁, M)`) to find a small `ε > 0`
  -- violating `two_scale_stopping_ineq`!
  have hev_opt1 := (hDRS δ_g hδ0 hδ1 v₁ hv1_pos).eventually
    (Ioo_mem_nhds (show 0 < OPT_Gauss δ_g v₁ from hOPT1_pos)
      (show OPT_Gauss δ_g v₁ < OPT_Gauss δ_g v₁ + η / (C + 1) by linarith [div_pos hη_pos (by linarith : 0 < C + 1)]))
  have hev_opt2 := (hDRS δ_g hδ0 hδ1 v₂ hv₂_pos).eventually
    (Ioo_mem_nhds (show 0 < OPT_Gauss δ_g v₂ from hOPT2_pos)
      (show OPT_Gauss δ_g v₂ < OPT_Gauss δ_g v₂ + 1 / (C + 1) by linarith [div_pos one_pos (by linarith : 0 < C + 1)]))
  have hev_biv := (hBiv v₁ v₂ u₁ M hv1_pos hv1_lt_v2 (le_of_lt hu1_pos) (le_of_lt hM_pos)).eventually
    (Ioi_mem_nhds (show δ_g + c₀ / 3 < deltaGauss u₁ v₁ + twoScaleGaussTerm v₁ v₂ u₁ M by linarith))
  have hev_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < ε ∧ ε < ε₀ ∧ ε < Real.sqrt (min v₁ ((v₂ - v₁) / 2)) := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < ε₀ := nhdsWithin_le_nhds (Iio_mem_nhds hε₀)
    have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < Real.sqrt (min v₁ ((v₂ - v₁) / 2)) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr (lt_min hv1_pos (by linarith))))
    exact h1.and (h2.and h3)
  have hall := hev_eps.and (hev_opt1.and (hev_opt2.and hev_biv))
  obtain ⟨ε, ⟨hε_pos, hε_lt0, hε_small⟩, hopt1, hopt2, hbiv⟩ := hall.exists
  simp only [hε_pos, ↓reduceDIte] at hopt1 hopt2 hbiv
  set t₁ := Nat.floor (v₁ / ε ^ 2)
  set t₂ := Nat.floor (v₂ / ε ^ 2)
  have hε_sq_lt : ε ^ 2 < min v₁ ((v₂ - v₁) / 2) := by
    have hsq := pow_lt_pow_left₀ hε_small (le_of_lt hε_pos) two_ne_zero
    rwa [Real.sq_sqrt (le_of_lt (lt_min hv1_pos (by linarith)))] at hsq
  have ht₁ : 1 ≤ t₁ := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div (sq_pos_of_pos hε_pos)]
    exact le_of_lt (lt_of_lt_of_le hε_sq_lt (min_le_left _ _))
  have ht12 : t₁ < t₂ := by
    have h1 : (t₁ : ℝ) ≤ v₁ / ε ^ 2 := Nat.floor_le (by positivity)
    have h2 : v₂ / ε ^ 2 - 1 < (t₂ : ℝ) := Nat.sub_one_lt_floor _
    have h3 : 2 < (v₂ - v₁) / ε ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hε_pos)]
      have := lt_of_lt_of_le hε_sq_lt (min_le_right _ _); linarith
    have h4 : (t₁ : ℝ) < (t₂ : ℝ) := by
      have : v₂ / ε ^ 2 - v₁ / ε ^ 2 = (v₂ - v₁) / ε ^ 2 := by ring
      linarith
    exact Nat.cast_lt.mp h4
  have hle1 : C * OPT δ_g (List.replicate t₁ (Param.pure ε (le_of_lt hε_pos))) ≤ u₁ := by
    have h1 : C * OPT δ_g (List.replicate t₁ (Param.pure ε (le_of_lt hε_pos))) ≤
        C * (OPT_Gauss δ_g v₁ + η / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hopt1.2) hC
    have h2 : C * (η / (C + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC] : 0 < C + 1)]; nlinarith only [hC, hη_pos]
    have hu1_def : u₁ = C * OPT_Gauss δ_g v₁ + η := rfl
    linarith only [h1, h2, hu1_def]
  have hle2 : C * OPT δ_g (List.replicate t₂ (Param.pure ε (le_of_lt hε_pos))) ≤ M := by
    have h1 : C * OPT δ_g (List.replicate t₂ (Param.pure ε (le_of_lt hε_pos))) ≤
        C * (OPT_Gauss δ_g v₂ + 1 / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hopt2.2) hC
    have h2 : C * (1 / (C + 1)) ≤ 1 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC] : 0 < C + 1)]; nlinarith only [hC]
    have hM_def : M = C * OPT_Gauss δ_g v₂ + 1 := rfl
    linarith only [h1, h2, hM_def]
  have hU1 : U (List.replicate t₁ (Param.pure ε (le_of_lt hε_pos))) ≤ ENNReal.ofReal u₁ :=
    le_trans (hU ε hε_pos hε_lt0 t₁ ht₁ hopt1.1) (ENNReal.ofReal_le_ofReal hle1)
  have hU2 : U (List.replicate t₂ (Param.pure ε (le_of_lt hε_pos))) ≤ ENNReal.ofReal M :=
    le_trans (hU ε hε_pos hε_lt0 t₂ (by omega) hopt2.1) (ENNReal.ofReal_le_ofReal hle2)
  have hub := two_scale_stopping_ineq hε_pos (le_of_lt hu1_pos) (le_of_lt hM_pos) hD2 ht₁ ht12 hU1 hU2
  linarith only [hbiv, hub, hc₀_pos]

/-! ## Shared Donsker Functional CLT Hypothesis (Items 8 and 3) -/

/-- **Donsker's functional CLT (Portmanteau for open crossing sets) for `RR(ε)` privacy loss**
(published theorem hypothesis — Billingsley 1999 Thm. 14.1 / Jacod–Shiryaev 2003 Thm. VIII.3.33,
completely independent of any odometer `U`):
on a probability space `(Ω, P)` carrying standard Brownian motion `B : Ω → ℝ → ℝ`,
for every `0 ≤ a < b`, every continuous `f : ℝ → ℝ`, and every `δ ≥ 0`, if the discrete
`RR(ε)` crossing probability over `t ∈ [max 1 ⌈a / ε²⌉, ⌊b / ε²⌋]` is `≤ δ` for all
sufficiently small `ε > 0`, then `P[∃ s ∈ (a, b), B(s) + s / 2 > f(s)] ≤ δ`. -/
structure RRDonskerInvariance (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) : Prop where
  crossing_le : ∀ (a b : ℝ), 0 ≤ a → a < b → ∀ (f : ℝ → ℝ), Continuous f →
    ∀ (δ : ℝ), 0 ≤ δ →
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        if hε : 0 < ε then
          let t₁ := max 1 (Nat.ceil (a / ε ^ 2))
          let t₂ := Nat.floor (b / ε ^ 2)
          let R := rrInfAdv ε (le_of_lt hε)
          ∑ w ∈ (histSupp R t₂).filter (fun w =>
            ∃ t ∈ Finset.Icc t₁ t₂, privLoss R (w.drop (t₂ - t)) > (f ((t : ℝ) * ε ^ 2) : EReal)),
            transP R w ≤ δ
        else True) →
      P {ω | ∃ s ∈ Ioo a b, B ω s + s / 2 > f s} ≤ ENNReal.ofReal δ

/-! ## Item 8: Theorem 7(a) Multi-Scale Statement -/

/-- Multi-scale freezing adversary: freezes to `nullDist` once `RR(ε)` exceeds `u` within the
first `T₁` rounds; otherwise continues running `RR(ε)` after round `T₁`. -/
noncomputable def multiScaleFreezingAdv (ε : ℝ) (hε : 0 ≤ ε) (T₁ : ℕ) (u : ℝ) : AdaptiveAdversary where
  param _ := Param.pure ε hε
  p h := if rrExceeded ε hε u (h.drop (h.length - T₁)) then nullDist else rrP ε
  q h := if rrExceeded ε hε u (h.drop (h.length - T₁)) then nullDist else rrQ ε
  isDP h := by
    split_ifs
    · exact null_isDP ε 0 hε le_rfl
    · exact rr_isDP hε

lemma multiScaleFreezingAdv_isPure {ε : ℝ} (hε : 0 ≤ ε) (T₁ : ℕ) (u : ℝ) :
    (multiScaleFreezingAdv ε hε T₁ u).IsPure := fun _ => rfl

lemma multiScaleFreezingAdv_sched {ε : ℝ} (hε : 0 ≤ ε) (T₁ : ℕ) (u : ℝ) (h : List ℕ) :
    sched (multiScaleFreezingAdv ε hε T₁ u) h = List.replicate h.length (Param.pure ε hε) := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [sched, ih, List.length_cons, List.replicate_succ']; rfl

/-- **Unconditional discrete core of Theorem 7(a) (multi-scale):**
If `U` is `D1ValidPure δ_g`, `1 ≤ T₁ ≤ T₂`, `0 ≤ u`, and
`U((ε, 0)^t) ≤ ENNReal.ofReal (f (t ε²))` for all `t ∈ [T₁, T₂]` with `f(T₁ ε²) = u`,
then on non-adaptive `RR(ε)`:
`P[∃ t ∈ [1, T₂], S_t > if t ≤ T₁ then u else f(t ε²)] ≤ δ_g`. -/
theorem multiScale_freezing_prob_le {δ_g ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u)
    {U : Odometer} (hD1 : D1ValidPure δ_g U)
    {T₁ T₂ : ℕ} (hT1 : 1 ≤ T₁) (hT12 : T₁ ≤ T₂)
    (f : ℝ → ℝ) (hf_nn : ∀ t ∈ Finset.Icc T₁ T₂, 0 ≤ f ((t : ℝ) * ε ^ 2))
    (hU_T1 : U (List.replicate T₁ (Param.pure ε (le_of_lt hε))) ≤ ENNReal.ofReal u)
    (hU_ge : ∀ t ∈ Finset.Icc T₁ T₂,
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤ ENNReal.ofReal (f ((t : ℝ) * ε ^ 2))) :
    let R := rrInfAdv ε (le_of_lt hε)
    ∑ w ∈ (histSupp R T₂).filter (fun w =>
      ∃ t ∈ Finset.Icc 1 T₂,
        privLoss R (w.drop (T₂ - t)) > ((if t ≤ T₁ then u else f ((t : ℝ) * ε ^ 2) : ℝ) : EReal)),
      transP R w ≤ δ_g := by
  intro R
  set F := multiScaleFreezingAdv ε (le_of_lt hε) T₁ u
  -- Split the `R`-event into: (E1) `rrExceeded ε _ u (w.drop (T₂ - T₁)) = true` (crossed `u` during `[1, T₁]`)
  -- and (E2) did NOT cross `u` during `[1, T₁]`, and crossed `f(t ε²)` at some `t ∈ [T₁, T₂]`.
  have hdrop_len : ∀ w ∈ histSupp R T₂, (w.drop (T₂ - T₁)).length = T₁ := by
    intro w hw; rw [List.length_drop, mem_histSupp_length hw]; omega
  -- Helper: on any history `w` with `rrExceeded ε _ u (w.drop (w.length - T₁)) = false`, `F` and `R` agree!
  have hagree : ∀ w : List ℕ, rrExceeded ε (le_of_lt hε) u (w.drop (w.length - T₁)) = false →
      transP F w = transP R w ∧ transQ F w = transQ R w ∧ privLoss F w = privLoss R w := by
    intro w
    induction w with
    | nil => intro _; simp [transP, transQ, privLoss]
    | cons y h ih =>
      intro hnf
      have hnf_h : rrExceeded ε (le_of_lt hε) u (h.drop (h.length - T₁)) = false := by
        by_cases hl : h.length < T₁
        · have h1 : (y :: h).length - T₁ = 0 := by simp; omega
          have h2 : h.length - T₁ = 0 := by omega
          rw [h1, List.drop_zero] at hnf
          rw [h2, List.drop_zero]
          simp only [rrExceeded, Bool.or_eq_false_iff] at hnf
          exact hnf.1
        · have h1 : (y :: h).length - T₁ = (h.length - T₁) + 1 := by simp; omega
          rwa [h1, List.drop_succ_cons] at hnf
      have ⟨hp, hq, _⟩ := ih hnf_h
      have hp' : transP F (y :: h) = transP R (y :: h) := by
        simp only [transP, hp]; simp [F, R, multiScaleFreezingAdv, rrInfAdv, hnf_h]
      have hq' : transQ F (y :: h) = transQ R (y :: h) := by
        simp only [transQ, hq]; simp [F, R, multiScaleFreezingAdv, rrInfAdv, hnf_h]
      exact ⟨hp', hq', by simp [privLoss, hp', hq']⟩
  -- For `w` of length `≤ T₁`, `F` agrees identically with `freezingAdv ε (le_of_lt hε) u`!
  have hF_eq_freeze : ∀ k ≤ T₁,
      histSupp F k = histSupp (freezingAdv ε (le_of_lt hε) u) k ∧
      (∀ w : List ℕ, w.length ≤ k →
        transP F w = transP (freezingAdv ε (le_of_lt hε) u) w ∧
        transQ F w = transQ (freezingAdv ε (le_of_lt hε) u) w ∧
        privLoss F w = privLoss (freezingAdv ε (le_of_lt hε) u) w) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨rfl, fun w hw => ?_⟩
      cases w with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp at hw
    | succ k ih =>
      intro hk
      have ⟨hsupp, hval⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · unfold histSupp; rw [hsupp]
        apply Finset.biUnion_congr rfl
        intro w hw
        have hl : w.length = k := mem_histSupp_length hw
        have hsub0 : w.length - T₁ = 0 := by omega
        simp [F, multiScaleFreezingAdv, freezingAdv, hsub0]
      · intro w hw
        cases w with
        | nil => exact ⟨rfl, rfl, rfl⟩
        | cons y w' =>
          have hl' : w'.length ≤ k := by simp at hw; omega
          have hsub0 : w'.length - T₁ = 0 := by omega
          have ⟨hp, hq, _⟩ := hval w' hl'
          have hp' : transP F (y :: w') = transP (freezingAdv ε (le_of_lt hε) u) (y :: w') := by
            simp only [transP]; rw [hp]; simp [F, multiScaleFreezingAdv, freezingAdv, hsub0]
          have hq' : transQ F (y :: w') = transQ (freezingAdv ε (le_of_lt hε) u) (y :: w') := by
            simp only [transQ]; rw [hq]; simp [F, multiScaleFreezingAdv, freezingAdv, hsub0]
          exact ⟨hp', hq', by simp [privLoss, hp', hq']⟩
  -- Unfrozen histories at any horizon `k ≥ T₁` have identical support and `transP` under `F` and `R`!
  have hsupp_unfrozen : ∀ k : ℕ,
      (histSupp F k).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (k - T₁)) = false) =
      (histSupp R k).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (k - T₁)) = false) := by
    intro k
    induction k with
    | zero => simp [histSupp, rrExceeded]
    | succ k ih =>
      ext x
      simp only [Finset.mem_filter]
      cases x with
      | nil =>
        constructor
        · rintro ⟨hx, _⟩; have := mem_histSupp_length hx; simp at this
        · rintro ⟨hx, _⟩; have := mem_histSupp_length hx; simp at this
      | cons y h =>
        have hdrop_step : ∀ (a : ℕ), rrExceeded ε (le_of_lt hε) u ((y :: h).drop (k + 1 - T₁)) = false →
            rrExceeded ε (le_of_lt hε) u (h.drop (k - T₁)) = false := by
          intro _ hnf
          by_cases hk : k < T₁
          · have h1 : k + 1 - T₁ = 0 := by omega
            have h2 : k - T₁ = 0 := by omega
            rw [h1, List.drop_zero] at hnf; rw [h2, List.drop_zero]
            simp only [rrExceeded, Bool.or_eq_false_iff] at hnf; exact hnf.1
          · have h1 : k + 1 - T₁ = (k - T₁) + 1 := by omega
            rwa [h1, List.drop_succ_cons] at hnf
        constructor
        · rintro ⟨hx, hnf⟩
          have hnf_h := hdrop_step 0 hnf
          unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨h', hh', hy⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hl : h'.length = k := mem_histSupp_length hh'
          have hh'_R : h' ∈ histSupp R k := by
            have : h' ∈ (histSupp F k).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (k - T₁)) = false) :=
              Finset.mem_filter.mpr ⟨hh', hnf_h⟩
            rw [ih] at this; exact (Finset.mem_filter.mp this).1
          have hy'_R : y' ∈ (R.p h').supp ∪ (R.q h').supp := by
            simpa [F, R, multiScaleFreezingAdv, rrInfAdv, hl, hnf_h] using hy'
          exact ⟨Finset.mem_biUnion.mpr ⟨h', hh'_R, Finset.mem_image.mpr ⟨y', hy'_R, rfl⟩⟩, hnf⟩
        · rintro ⟨hx, hnf⟩
          have hnf_h := hdrop_step 0 hnf
          unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨h', hh', hy⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hl : h'.length = k := mem_histSupp_length hh'
          have hh'_F : h' ∈ histSupp F k := by
            have : h' ∈ (histSupp R k).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (k - T₁)) = false) :=
              Finset.mem_filter.mpr ⟨hh', hnf_h⟩
            rw [← ih] at this; exact (Finset.mem_filter.mp this).1
          have hy'_F : y' ∈ (F.p h').supp ∪ (F.q h').supp := by
            simpa [F, R, multiScaleFreezingAdv, rrInfAdv, hl, hnf_h] using hy'
          exact ⟨Finset.mem_biUnion.mpr ⟨h', hh'_F, Finset.mem_image.mpr ⟨y', hy'_F, rfl⟩⟩, hnf⟩
  -- Split the target sum over `R` into `frozen` (`rrExceeded (w.drop (T₂ - T₁)) = true`) and `unfrozen`!
  let E_R := (histSupp R T₂).filter (fun w =>
    ∃ t ∈ Finset.Icc 1 T₂,
      privLoss R (w.drop (T₂ - t)) > ((if t ≤ T₁ then u else f ((t : ℝ) * ε ^ 2) : ℝ) : EReal))
  let E_R_fr := E_R.filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true)
  let E_R_un := E_R.filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false)
  have hER_split : ∑ w ∈ E_R, transP R w = ∑ w ∈ E_R_fr, transP R w + ∑ w ∈ E_R_un, transP R w := by
    have h1 := Finset.sum_filter_add_sum_filter_not E_R
      (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) (transP R)
    have h2 : E_R.filter (fun w => ¬ rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) = E_R_un := by
      ext w; simp [E_R_un, Bool.not_eq_true]
    rw [← h1, h2]
  -- Now compare with the `(D1)` event `D1_F` for `F` at horizon `T₂`!
  let D1_F := (histSupp F T₂).filter (fun w =>
    ∃ t ∈ Finset.Icc 1 T₂, privLoss F (w.drop (T₂ - t)) > (U (sched F (w.drop (T₂ - t))) : EReal))
  let D1_F_fr := D1_F.filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true)
  let D1_F_un := D1_F.filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false)
  have hDF_split : ∑ w ∈ D1_F_fr, transP F w + ∑ w ∈ D1_F_un, transP F w = ∑ w ∈ D1_F, transP F w := by
    have h1 := Finset.sum_filter_add_sum_filter_not D1_F
      (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) (transP F)
    have h2 : D1_F.filter (fun w => ¬ rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) = D1_F_un := by
      ext w; simp [D1_F_un, Bool.not_eq_true]
    rwa [h2] at h1
  -- (A) Unfrozen part: `E_R_un ⊆ D1_F_un` and `transP R = transP F` on it!
  have hun_le : ∑ w ∈ E_R_un, transP R w ≤ ∑ w ∈ D1_F_un, transP F w := by
    have hsub : E_R_un ⊆ D1_F_un := by
      intro w hw
      simp only [E_R_un, E_R, D1_F_un, D1_F, Finset.mem_filter] at hw ⊢
      rcases hw with ⟨⟨hwR, t, ht, hgt⟩, hnf⟩
      have hwF : w ∈ histSupp F T₂ := by
        have : w ∈ (histSupp R T₂).filter (fun z => rrExceeded ε (le_of_lt hε) u (z.drop (T₂ - T₁)) = false) :=
          Finset.mem_filter.mpr ⟨hwR, hnf⟩
        rw [← hsupp_unfrozen T₂] at this; exact (Finset.mem_filter.mp this).1
      have hlen_w : w.length = T₂ := mem_histSupp_length hwR
      -- `t` must satisfy `T₁ < t` (since `rrExceeded (w.drop (T₂ - T₁)) = false` rules out `t ≤ T₁`)!
      have ht_gt : T₁ < t := by
        by_contra hle; push Not at hle
        simp only [hle, ↓reduceIte] at hgt
        have hdrop1 : (w.drop (T₂ - T₁)).drop (T₁ - t) = w.drop (T₂ - t) := by
          rw [List.drop_drop]; congr 1; omega
        have hex : rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true := by
          rw [rrExceeded_iff_exists, hdrop_len w hwR]
          exact ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, hle⟩, by rwa [hdrop1]⟩
        simp [hex] at hnf
      simp only [not_le.mpr ht_gt, ↓reduceIte] at hgt
      have ht_le : t ≤ T₂ := (Finset.mem_Icc.mp ht).2
      have hlen_drop : (w.drop (T₂ - t)).length = t := by rw [List.length_drop, hlen_w]; omega
      have hnf_drop : rrExceeded ε (le_of_lt hε) u ((w.drop (T₂ - t)).drop ((w.drop (T₂ - t)).length - T₁)) = false := by
        rw [hlen_drop, List.drop_drop, show T₂ - t + (t - T₁) = T₂ - T₁ by omega]; exact hnf
      have hpl_eq := (hagree (w.drop (T₂ - t)) hnf_drop).2.2
      refine ⟨⟨hwF, t, ht, ?_⟩, hnf⟩
      rw [hpl_eq, multiScaleFreezingAdv_sched, hlen_drop]
      have hU_le := hU_ge t (Finset.mem_Icc.mpr ⟨le_of_lt ht_gt, ht_le⟩)
      have hU_er : (U (List.replicate t (Param.pure ε (le_of_lt hε))) : EReal) ≤
          ((f ((t : ℝ) * ε ^ 2) : ℝ) : EReal) := by
        have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hU_le
        rwa [EReal.coe_ennreal_ofReal, max_eq_left (hf_nn t (Finset.mem_Icc.mpr ⟨le_of_lt ht_gt, ht_le⟩))] at h1
      exact lt_of_le_of_lt hU_er hgt
    have heq : ∑ w ∈ E_R_un, transP R w = ∑ w ∈ E_R_un, transP F w := by
      apply Finset.sum_congr rfl
      intro w hw
      simp only [E_R_un, E_R, Finset.mem_filter] at hw
      have hlen : w.length = T₂ := mem_histSupp_length hw.1.1
      have hnf := hw.2
      rw [← hlen] at hnf
      exact (hagree w hnf).1.symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => transP_nonneg F w)
  -- (B) Frozen part: every `w ∈ histSupp F T₂` with `transP F w > 0` and `rrExceeded (w.drop (T₂ - T₁)) = true`
  -- has `privLoss F (w.drop (T₂ - T₁)) > u ≥ U((ε, 0)^{T₁})`, so it lies in `D1_F_fr`!
  -- And total frozen mass under `F` equals total frozen mass under `R` (by complementation with `hsupp_unfrozen T₂`)!
  have hfr_le : ∑ w ∈ E_R_fr, transP R w ≤ ∑ w ∈ D1_F_fr, transP F w := by
    have hun_eq : ∑ w ∈ (histSupp F T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false), transP F w =
        ∑ w ∈ (histSupp R T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false), transP R w := by
      rw [hsupp_unfrozen T₂]
      apply Finset.sum_congr rfl
      intro w hw
      have hlen : w.length = T₂ := mem_histSupp_length (Finset.mem_filter.mp hw).1
      have hnf := (Finset.mem_filter.mp hw).2
      rw [← hlen] at hnf
      exact (hagree w hnf).1
    have hfr_tot_eq : ∑ w ∈ (histSupp R T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true), transP R w =
        ∑ w ∈ (histSupp F T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true), transP F w := by
      have hR1 := Finset.sum_filter_add_sum_filter_not (histSupp R T₂)
        (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) (transP R)
      have hF1 := Finset.sum_filter_add_sum_filter_not (histSupp F T₂)
        (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) (transP F)
      have hR2 : (histSupp R T₂).filter (fun w => ¬ rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) =
          (histSupp R T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false) := by
        ext w; simp [Bool.not_eq_true]
      have hF2 : (histSupp F T₂).filter (fun w => ¬ rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) =
          (histSupp F T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = false) := by
        ext w; simp [Bool.not_eq_true]
      rw [hR2, sum_histSupp_transP] at hR1
      rw [hF2, sum_histSupp_transP] at hF1
      linarith
    have hER_fr_le : ∑ w ∈ E_R_fr, transP R w ≤
        ∑ w ∈ (histSupp R T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true), transP R w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => transP_nonneg R w)
      intro w hw; simp only [E_R_fr, E_R, Finset.mem_filter] at hw ⊢; exact ⟨hw.1.1, hw.2⟩
    -- Show every frozen `w ∈ histSupp F T₂` with `transP F w > 0` lies in `D1_F_fr`!
    have hfr_eq_D1 : ∑ w ∈ (histSupp F T₂).filter (fun w => rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true), transP F w ≤
        ∑ w ∈ D1_F_fr, transP F w := by
      have hDF_eq : D1_F_fr = (histSupp F T₂).filter (fun w => w ∈ D1_F ∧ rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true) := by
        ext w; simp only [D1_F_fr, Finset.mem_filter]
        constructor
        · rintro ⟨hwD, hfr⟩
          have hwS : w ∈ histSupp F T₂ := by simp only [D1_F, Finset.mem_filter] at hwD; exact hwD.1
          exact ⟨hwS, hwD, hfr⟩
        · rintro ⟨_, hwD, hfr⟩; exact ⟨hwD, hfr⟩
      rw [hDF_eq, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro w hw
      by_cases hfr : rrExceeded ε (le_of_lt hε) u (w.drop (T₂ - T₁)) = true
      · simp only [hfr, ↓reduceIte]
        by_cases hp0 : transP F w = 0
        · split_ifs <;> simp [hp0]
        · have hp_pos : 0 < transP F w := lt_of_le_of_ne (transP_nonneg F w) (Ne.symm hp0)
          have hlen_w : w.length = T₂ := mem_histSupp_length hw
          set w1 := w.drop (T₂ - T₁)
          have hw1_len : w1.length = T₁ := by rw [List.length_drop, hlen_w]; omega
          have hp_w1 : 0 < transP F w1 := by
            have hmono : ∀ (a b : List ℕ), 0 < transP F (a ++ b) → 0 < transP F b := by
              intro a; induction a with
              | nil => intro b h; exact h
              | cons y a' iha =>
                intro b h
                apply iha b
                by_contra hle; have h0 : transP F (a' ++ b) = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg F _)
                simp [transP, h0] at h
            exact hmono (w.take (T₂ - T₁)) w1 (by rwa [List.take_append_drop])
          have hpl_gt : privLoss F w1 > (u : EReal) := by
            have ⟨hp_eq, _, hpl_eq⟩ := (hF_eq_freeze T₁ le_rfl).2 w1 (le_of_eq hw1_len)
            rw [hpl_eq]
            -- On `freezingAdv`, `transP > 0` and `rrExceeded = true` implies `privLoss > u`!
            have hfr_gt : ∀ z : List ℕ, 0 < transP (freezingAdv ε (le_of_lt hε) u) z →
                rrExceeded ε (le_of_lt hε) u z = true →
                privLoss (freezingAdv ε (le_of_lt hε) u) z > (u : EReal) := by
              intro z
              induction z with
              | nil => intro _ h; simp [rrExceeded] at h
              | cons y z' ihz =>
                intro hpz hex
                have hpz' : 0 < transP (freezingAdv ε (le_of_lt hε) u) z' := by
                  by_contra hle; have h0 : transP (freezingAdv ε (le_of_lt hε) u) z' = 0 :=
                    le_antisymm (not_lt.mp hle) (transP_nonneg _ _)
                  simp [transP, h0] at hpz
                have hpy : 0 < ((freezingAdv ε (le_of_lt hε) u).p z').pmf y := by
                  by_contra hle; have h0 : ((freezingAdv ε (le_of_lt hε) u).p z').pmf y = 0 :=
                    le_antisymm (not_lt.mp hle) (((freezingAdv ε (le_of_lt hε) u).p z').nonneg y)
                  simp [transP, h0] at hpz
                cases hex' : rrExceeded ε (le_of_lt hε) u z' with
                | true =>
                  have hy0 : y = 0 := by
                    simp only [freezingAdv, hex', ↓reduceIte, nullDist, FinDist.dirac] at hpy
                    by_contra hne; simp [hne] at hpy
                  have hpl1 : privLoss (freezingAdv ε (le_of_lt hε) u) (y :: z') =
                      privLoss (freezingAdv ε (le_of_lt hε) u) z' := by
                    have hpmf1 : ((freezingAdv ε (le_of_lt hε) u).p z').pmf y = 1 := by
                      simp [freezingAdv, hex', nullDist, FinDist.dirac, hy0]
                    have hpmf2 : ((freezingAdv ε (le_of_lt hε) u).q z').pmf y = 1 := by
                      simp [freezingAdv, hex', nullDist, FinDist.dirac, hy0]
                    simp [privLoss, transP, transQ, hpmf1, hpmf2]
                  rw [hpl1]; exact ihz hpz' hex'
                | false =>
                  simp only [rrExceeded, hex', Bool.false_or, decide_eq_true_eq] at hex
                  -- When `rrExceeded z' = false`, `freezingAdv` agrees with `R` on `y :: z'`!
                  have hfz : ∀ v : List ℕ, rrExceeded ε (le_of_lt hε) u v = false →
                      transP (freezingAdv ε (le_of_lt hε) u) v = transP R v ∧
                      transQ (freezingAdv ε (le_of_lt hε) u) v = transQ R v := by
                    intro v; induction v with
                    | nil => intro _; exact ⟨rfl, rfl⟩
                    | cons a v' ihv =>
                      intro hnfv; simp only [rrExceeded, Bool.or_eq_false_iff] at hnfv
                      have ⟨h1, h2⟩ := ihv hnfv.1
                      exact ⟨by simp only [transP]; rw [h1]; simp [freezingAdv, R, rrInfAdv, hnfv.1],
                             by simp only [transQ]; rw [h2]; simp [freezingAdv, R, rrInfAdv, hnfv.1]⟩
                  have ⟨h1, h2⟩ := hfz z' hex'
                  have hpl1 : privLoss (freezingAdv ε (le_of_lt hε) u) (y :: z') = privLoss R (y :: z') := by
                    have hp_eq' : transP (freezingAdv ε (le_of_lt hε) u) (y :: z') = transP R (y :: z') := by
                      simp only [transP]; rw [h1]; simp [freezingAdv, R, rrInfAdv, hex']
                    have hq_eq' : transQ (freezingAdv ε (le_of_lt hε) u) (y :: z') = transQ R (y :: z') := by
                      simp only [transQ]; rw [h2]; simp [freezingAdv, R, rrInfAdv, hex']
                    simp [privLoss, hp_eq', hq_eq']
                  rwa [hpl1]
            exact hfr_gt w1 (by rwa [← hp_eq]) hfr
          have hw_in : w ∈ D1_F := by
            simp only [D1_F, Finset.mem_filter]
            refine ⟨hw, T₁, Finset.mem_Icc.mpr ⟨hT1, hT12⟩, ?_⟩
            rw [multiScaleFreezingAdv_sched, hw1_len]
            have hU_er : (U (List.replicate T₁ (Param.pure ε (le_of_lt hε))) : EReal) ≤ (u : EReal) := by
              have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hU_T1
              rwa [EReal.coe_ennreal_ofReal, max_eq_left hu] at h1
            exact lt_of_le_of_lt hU_er hpl_gt
          simp [hw_in]
      · simp [hfr]
    linarith
  have hd1 := hD1 F (multiScaleFreezingAdv_isPure (le_of_lt hε) T₁ u) T₂
  linarith

/-- **Theorem 7(a) (Closing multi-scale statement):**
If a continuous non-decreasing function `g : ℝ → ℝ` with `g ≥ 0` on `[v_min, ∞)` (`v_min > 0`)
satisfies `U((ε, 0)^{⌊v / ε²⌋}) ≤ g(v) + o(1)` uniformly on compact subsets of `[v_min, ∞)`,
then under `RRDonskerInvariance`,
`P[∃ s > 0, B(s) + s / 2 > g(max(s, v_min))] ≤ δ_g`. -/
theorem freezing_multiscale_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → ℝ → ℝ}
    (hDonsker : RRDonskerInvariance Ω P B)
    {δ_g v_min : ℝ} (hδ0 : 0 < δ_g) (hv_min : 0 < v_min)
    {U : Odometer} (hD1 : D1ValidPure δ_g U)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : MonotoneOn g (Ici v_min))
    (hg_nn : ∀ v ≥ v_min, 0 ≤ g v)
    (hU_unif : ∀ (v_max η : ℝ), v_min < v_max → 0 < η →
      ∃ ε₁ > 0, ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₁ →
        ∀ v ∈ Icc v_min v_max,
          U (List.replicate (Nat.floor (v / ε ^ 2)) (Param.pure ε (le_of_lt hε))) ≤
            ENNReal.ofReal (g v + η)) :
    P {ω | ∃ s > 0, B ω s + s / 2 > g (max s v_min)} ≤ ENNReal.ofReal δ_g := by
  -- Step 1: For every `v_max > v_min` and `η > 0`, show
  -- `P {ω | ∃ s ∈ Ioo 0 v_max, B ω s + s / 2 > g (max s v_min) + η} ≤ ENNReal.ofReal δ_g`.
  have hstep : ∀ (v_max η : ℝ), v_min < v_max → 0 < η →
      P {ω | ∃ s ∈ Ioo 0 v_max, B ω s + s / 2 > g (max s v_min) + η} ≤ ENNReal.ofReal δ_g := by
    intro v_max η hv_max hη
    have hf_cont : Continuous (fun s : ℝ => g (max s v_min) + η) :=
      (hg_cont.comp (continuous_id.max continuous_const)).add continuous_const
    apply hDonsker.crossing_le 0 v_max le_rfl (lt_trans hv_min hv_max)
      (fun s => g (max s v_min) + η) hf_cont δ_g (le_of_lt hδ0)
    -- Use uniform continuity of `g` on `[v_min, v_max + 1]` to absorb the `ε²` rounding error into `η / 2`.
    obtain ⟨ε₁, hε₁, hU1⟩ := hU_unif (v_max + 1) (η / 2) (by linarith) (by positivity)
    have huc : UniformContinuousOn g (Icc v_min (v_max + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    obtain ⟨δ_u, hδ_u, hδ_u_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (by positivity)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < ε ∧ ε < ε₁ ∧ ε ^ 2 < min v_min (min 1 δ_u) := by
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < ε₁ := nhdsWithin_le_nhds (Iio_mem_nhds hε₁)
      have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < Real.sqrt (min v_min (min 1 δ_u)) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr (lt_min hv_min (lt_min zero_lt_one hδ_u))))
      exact (h1.and (h2.and h3)).mono fun ε ⟨hpos, hlt1, hlt_sq⟩ => by
        refine ⟨hpos, hlt1, ?_⟩
        have hsq := pow_lt_pow_left₀ hlt_sq (le_of_lt hpos) two_ne_zero
        rwa [Real.sq_sqrt (le_of_lt (lt_min hv_min (lt_min zero_lt_one hδ_u)))] at hsq
    refine hev.mono fun ε ⟨hε_pos, hε_lt1, hε_sq⟩ => ?_
    simp only [hε_pos, ↓reduceDIte, zero_div, Nat.ceil_zero, max_eq_left (Nat.zero_le 1)]
    set T₁ := Nat.floor (v_min / ε ^ 2)
    set T₂ := Nat.floor (v_max / ε ^ 2)
    have hT1 : 1 ≤ T₁ := by
      apply Nat.le_floor
      rw [Nat.cast_one, one_le_div (sq_pos_of_pos hε_pos)]
      exact le_of_lt (lt_of_lt_of_le hε_sq (min_le_left _ _))
    have hT12 : T₁ ≤ T₂ := Nat.floor_mono (div_le_div_of_nonneg_right (le_of_lt hv_max) (sq_nonneg ε))
    set u : ℝ := g v_min + η
    have hu_nn : 0 ≤ u := by linarith [hg_nn v_min le_rfl]
    have hU_T1 : U (List.replicate T₁ (Param.pure ε (le_of_lt hε_pos))) ≤ ENNReal.ofReal u :=
      le_trans (hU1 ε hε_pos hε_lt1 v_min ⟨le_rfl, by linarith⟩) (ENNReal.ofReal_le_ofReal (by linarith))
    have hU_ge : ∀ t ∈ Finset.Icc T₁ T₂,
        U (List.replicate t (Param.pure ε (le_of_lt hε_pos))) ≤
          ENNReal.ofReal (g (max ((t : ℝ) * ε ^ 2) v_min) + η) := by
      intro t ht
      have hvt_le : (t : ℝ) * ε ^ 2 ≤ v_max := by
        have h1 : (t : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        have h2 : (T₂ : ℝ) ≤ v_max / ε ^ 2 := Nat.floor_le (div_nonneg (le_of_lt (lt_trans hv_min hv_max)) (sq_nonneg ε))
        have := (le_div_iff₀ (sq_pos_of_pos hε_pos)).mp (le_trans h1 h2)
        linarith
      by_cases ht1 : t = T₁
      · subst ht1
        have hvt_le_vmin : (T₁ : ℝ) * ε ^ 2 ≤ v_min := by
          have := Nat.floor_le (div_nonneg (le_of_lt hv_min) (sq_nonneg ε))
          exact (le_div_iff₀ (sq_pos_of_pos hε_pos)).mp this
        rw [max_eq_right hvt_le_vmin]
        exact hU_T1
      · have ht_gt : T₁ < t := lt_of_le_of_ne (Finset.mem_Icc.mp ht).1 (Ne.symm ht1)
        have hvt_ge : v_min < (t : ℝ) * ε ^ 2 := by
          have h1 : v_min / ε ^ 2 < (T₁ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (T₁ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht_gt
          exact (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp (lt_of_lt_of_le h1 h2)
        rw [max_eq_left (le_of_lt hvt_ge)]
        have hfl : Nat.floor (((t : ℝ) * ε ^ 2) / ε ^ 2) = t := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt (sq_pos_of_pos hε_pos)), Nat.floor_natCast]
        have hmem : (t : ℝ) * ε ^ 2 ∈ Icc v_min (v_max + 1) := ⟨le_of_lt hvt_ge, by linarith⟩
        have hu := hU1 ε hε_pos hε_lt1 ((t : ℝ) * ε ^ 2) hmem
        rw [hfl] at hu
        exact le_trans hu (ENNReal.ofReal_le_ofReal (by linarith))
    have hfr := multiScale_freezing_prob_le hε_pos hu_nn hD1 hT1 hT12
      (fun v => g (max v v_min) + η)
      (fun t ht => by linarith [hg_nn (max ((t : ℝ) * ε ^ 2) v_min) (le_max_right _ _)])
      hU_T1 hU_ge
    convert hfr using 2
    ext w; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_
    split_ifs with htle
    · have hvt_le : (t : ℝ) * ε ^ 2 ≤ v_min := by
        have h1 : (t : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast htle
        have h2 : (T₁ : ℝ) ≤ v_min / ε ^ 2 := Nat.floor_le (by positivity)
        exact (le_div_iff₀ (sq_pos_of_pos hε_pos)).mp (le_trans h1 h2)
      rw [max_eq_right hvt_le]
    · rfl
  -- Step 2: Take monotone increasing union over `k : ℕ` (`v_max = v_min + k + 1`, `η = 1 / (k + 1)`):
  -- `{ω | ∃ s > 0, B ω s + s / 2 > g (max s v_min)} = ⋃ k : ℕ, E_k`!
  let E : ℕ → Set Ω := fun k =>
    {ω | ∃ s ∈ Ioo 0 (v_min + (k : ℝ) + 1), B ω s + s / 2 > g (max s v_min) + 1 / ((k : ℝ) + 1)}
  have hE_mono : Monotone E := by
    intro j k hjk ω ⟨s, hs, hgt⟩
    refine ⟨s, ⟨hs.1, ?_⟩, ?_⟩
    · have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      linarith [hs.2]
    · have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
  have hunion : {ω | ∃ s > 0, B ω s + s / 2 > g (max s v_min)} = ⋃ k : ℕ, E k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E]
    constructor
    · rintro ⟨s, hs_pos, hgt⟩
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt s
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / (B ω s + s / 2 - g (max s v_min)))
      set m := max k₁ k₂
      refine ⟨m, s, ⟨hs_pos, ?_⟩, ?_⟩
      · have hm1 : (k₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left k₁ k₂
        linarith
      · have hdiff : 0 < B ω s + s / 2 - g (max s v_min) := by linarith
        have hm2 : (k₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right k₁ k₂
        have h1 : 1 / (B ω s + s / 2 - g (max s v_min)) < (m : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ hdiff).mp h1
        have h3 : 1 / ((m : ℝ) + 1) < B ω s + s / 2 - g (max s v_min) :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
        linarith
    · rintro ⟨k, s, hs, hgt⟩
      exact ⟨s, hs.1, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
  rw [hunion, hE_mono.measure_iUnion]
  exact iSup_le fun k => hstep (v_min + (k : ℝ) + 1) (1 / ((k : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-! ## Item 3: Theorem 7(b) with Separate Donsker + KPEF Hypotheses and All `v₁ > 0` -/

/-- **Unconditional KPEF implication for ALL `v₁ > 0` (including `v₁ ≤ 1`):**
If `ψ(v) = h(v) / √v` is positive and monotone on `[v₁, ∞)` with `v₁ > 0` and
`∫_{v₁}^∞ (ψ(v) / v) e^{-ψ(v)^2 / 2} dv < ∞`, then
`∀ c ∈ (0, 1), ∀ V, ∃ v ≥ max V (e^e), c * √(2 v log log v) ≤ h(v)`. -/
theorem kpef_limsup_ge_one_pos {v₁ : ℝ} (hv₁ : 0 < v₁) (h : ℝ → ℝ)
    (hψ_pos : ∀ v ≥ v₁, 0 < h v / Real.sqrt v)
    (hψ_mono : MonotoneOn (fun v => h v / Real.sqrt v) (Ici v₁))
    (hint : IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume) :
    ∀ c ∈ Ioo (0 : ℝ) 1, ∀ V : ℝ, ∃ v ≥ max V (Real.exp (Real.exp 1)),
      c * Real.sqrt (2 * v * Real.log (Real.log v)) ≤ h v := by
  -- Restrict to `v₁' := max v₁ 2 > 1` and apply `kpef_limsup_ge_one` directly!
  set v₁' : ℝ := max v₁ 2
  have hv₁'_gt1 : 1 < v₁' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hv₁_le : v₁ ≤ v₁' := le_max_left _ _
  exact kpef_limsup_ge_one hv₁'_gt1 h
    (fun v hv => hψ_pos v (le_trans hv₁_le hv))
    (hψ_mono.mono (Ici_subset_Ici.mpr hv₁_le))
    (hint.mono_set (Ioi_subset_Ioi hv₁_le))

/-- **KPEF integral test (Erdős 1942, Feller 1943) + Brownian shift 0-1 law**
(published theorem hypothesis purely about standard Brownian motion `(Ω, P, B)`,
completely independent of `RR(ε)`, `U`, and `δ_g`):
1. If `v₁ > 0` and `ψ` is continuous, positive, non-decreasing on `[v₁, ∞)` with
   `∫_{v₁}^∞ (ψ(v)/v) exp(-ψ(v)²/2) dv = ∞`, then `B(v) > √v ψ(v)` i.o. as `v → ∞` a.s.
2. Independent-increment shift (`B(v) = B(1) + B̃(v - 1)`): if `B(v) > √v ψ(v)` i.o. a.s.,
   then `B(v) > √v ψ(v) + Δ` i.o. a.s. for every `Δ : ℝ`. -/
structure BrownianKPEFTest (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) : Prop where
  kpef_div_io : ∀ (v₁ : ℝ), 0 < v₁ → ∀ (ψ : ℝ → ℝ),
    ContinuousOn ψ (Ici v₁) → (∀ v ≥ v₁, 0 < ψ v) → MonotoneOn ψ (Ici v₁) →
    ¬ IntegrableOn (fun v => (ψ v / v) * Real.exp (-(ψ v) ^ 2 / 2)) (Ioi v₁) volume →
    P {ω | ∀ M : ℝ, ∃ v > M, B ω v > Real.sqrt v * ψ v} = 1
  bm_shift_io : ∀ (ψ : ℝ → ℝ) (Δ : ℝ),
    P {ω | ∀ M : ℝ, ∃ v > M, B ω v > Real.sqrt v * ψ v} = 1 →
    P {ω | ∀ M : ℝ, ∃ v > M, B ω v > Real.sqrt v * ψ v + Δ} = 1

/-- **Theorem 7(b) (`thm:freezing-kpef`, Part (b), with separate honest hypotheses and all `v₁ > 0`):**
For every `δ_g ∈ (0, 1)`, every `v₁ > 0` (including `v₁ ≤ 1`), every valid pure-DP **(D2)**
odometer `U`, and every continuous `h : ℝ → ℝ` with `ψ(v) = h(v) / √v` positive and
non-decreasing on `[v₁, ∞)`, if `U((ε, 0)^t) ≤ t ε² / 2 + h(t ε²)` for all sufficiently small
`ε > 0` and all `t` with `t ε² ≥ v₁`, then assuming `RRDonskerInvariance` and `BrownianKPEFTest`:
1. `∫_{v₁}^∞ (ψ(v) / v) e^{-ψ(v)^2 / 2} dv < ∞`, and
2. `∀ c ∈ (0, 1), ∀ V, ∃ v ≥ max V (e^e), c √(2 v log log v) ≤ h(v)`. -/
theorem kpef_universal_barrier_honest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → ℝ → ℝ}
    (hDonsker : RRDonskerInvariance Ω P B)
    (hKPEF : BrownianKPEFTest Ω P B)
    {δ_g v₁ ε₀ : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hv₁ : 0 < v₁) (hε₀ : 0 < ε₀)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    (h : ℝ → ℝ) (hh_cont : Continuous h)
    (hψ_pos : ∀ v ≥ v₁, 0 < h v / Real.sqrt v)
    (hψ_mono : MonotoneOn (fun v => h v / Real.sqrt v) (Ici v₁))
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, v₁ ≤ (t : ℝ) * ε ^ 2 →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal ((t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2))) :
    IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume ∧
    ∀ c ∈ Ioo (0 : ℝ) 1, ∀ V : ℝ, ∃ v ≥ max V (Real.exp (Real.exp 1)),
      c * Real.sqrt (2 * v * Real.log (Real.log v)) ≤ h v := by
  set Δ : ℝ := Real.log (2 / (1 - δ_g))
  set p_bound : ℝ := 2 * δ_g / (1 + δ_g)
  have hp_bound_nn : 0 ≤ p_bound := by positivity
  have hp_bound_lt1 : p_bound < 1 := by
    simp only [p_bound]; rw [div_lt_one (by linarith)]; linarith
  -- Step 1: For every `k : ℕ`, apply `kpef_delta_crossing_bound` + `hDonsker` on `(v₁, v₁ + k + 1)`.
  have hstep : ∀ k : ℕ,
      P {ω | ∃ s ∈ Ioo v₁ (v₁ + (k : ℝ) + 1), B ω s > h s + Δ} ≤ ENNReal.ofReal p_bound := by
    intro k
    set v₂ : ℝ := v₁ + (k : ℝ) + 1
    have h1 : {ω | ∃ s ∈ Ioo v₁ v₂, B ω s > h s + Δ} =
        {ω | ∃ s ∈ Ioo v₁ v₂, B ω s + s / 2 > (s / 2 + h s + Δ)} := by
      ext ω; simp only [mem_setOf_eq]
      exact exists_congr fun s => and_congr_right fun _ => by constructor <;> intro h' <;> linarith
    rw [h1]
    have hf_cont : Continuous (fun s : ℝ => s / 2 + h s + Δ) :=
      ((continuous_id.div_const 2).add hh_cont).add continuous_const
    apply hDonsker.crossing_le v₁ v₂ (le_of_lt hv₁) (by simp only [v₂]; linarith [Nat.cast_nonneg (α := ℝ) k])
      (fun s => s / 2 + h s + Δ) hf_cont p_bound hp_bound_nn
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < ε ∧ ε < ε₀ ∧ ε < Real.sqrt (min v₁ (1 / 2)) := by
      have h1' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
      have h2' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < ε₀ := nhdsWithin_le_nhds (Iio_mem_nhds hε₀)
      have h3' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < Real.sqrt (min v₁ (1 / 2)) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr (lt_min hv₁ (by norm_num))))
      exact h1'.and (h2'.and h3')
    refine hev.mono fun ε ⟨hε_pos, hε_lt0, hε_small⟩ => ?_
    simp only [hε_pos, ↓reduceDIte]
    set t₁ := max 1 (Nat.ceil (v₁ / ε ^ 2))
    set t₂ := Nat.floor (v₂ / ε ^ 2)
    have hε_sq : ε ^ 2 < min v₁ (1 / 2) := by
      have hsq := pow_lt_pow_left₀ hε_small (le_of_lt hε_pos) two_ne_zero
      rwa [Real.sq_sqrt (le_of_lt (lt_min hv₁ (by norm_num)))] at hsq
    have ht₁ : 1 ≤ t₁ := le_max_left _ _
    have hvt₁ : v₁ ≤ (t₁ : ℝ) * ε ^ 2 := by
      have hceil : v₁ / ε ^ 2 ≤ (Nat.ceil (v₁ / ε ^ 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (v₁ / ε ^ 2) : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast le_max_right 1 _
      exact (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp (le_trans hceil hle)
    have ht12 : t₁ ≤ t₂ := by
      have hceil_lt : (Nat.ceil (v₁ / ε ^ 2) : ℝ) < v₁ / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hfl_gt : v₂ / ε ^ 2 - 1 < (t₂ : ℝ) := Nat.sub_one_lt_floor _
      have hgap : 2 < (v₂ - v₁) / ε ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hε_pos)]
        have : ε ^ 2 < 1 / 2 := lt_of_lt_of_le hε_sq (min_le_right _ _)
        have : 1 ≤ v₂ - v₁ := by simp only [v₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      have h1le : (1 : ℝ) ≤ (t₂ : ℝ) := by
        have : (1 : ℝ) ≤ v₂ / ε ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hε_pos)]
          have : ε ^ 2 < v₁ := lt_of_lt_of_le hε_sq (min_le_left _ _)
          simp only [v₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
        exact_mod_cast (Nat.le_floor (by rwa [Nat.cast_one] : ((1 : ℕ) : ℝ) ≤ v₂ / ε ^ 2))
      have hlt : (t₁ : ℝ) ≤ (t₂ : ℝ) := by
        have hdiff : v₂ / ε ^ 2 - v₁ / ε ^ 2 = (v₂ - v₁) / ε ^ 2 := by ring
        simp only [t₁]; push_cast
        exact max_le h1le (by linarith)
      exact Nat.cast_le.mp hlt
    exact kpef_delta_crossing_bound hδ0 hδ1 hε_pos hD2 ht₁ ht12 h
      (fun t ht => by
        have hvt : v₁ ≤ (t : ℝ) * ε ^ 2 := by
          have h1' : (t₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
          have := mul_le_mul_of_nonneg_right h1' (sq_nonneg ε)
          linarith
        have hhp : 0 < h ((t : ℝ) * ε ^ 2) := by
          have := hψ_pos ((t : ℝ) * ε ^ 2) hvt
          exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (lt_of_lt_of_le hv₁ hvt))).mp this
        linarith)
      (fun t ht => by
        have hvt : v₁ ≤ (t : ℝ) * ε ^ 2 := by
          have h1' : (t₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
          have := mul_le_mul_of_nonneg_right h1' (sq_nonneg ε)
          linarith
        exact hU ε hε_pos hε_lt0 t hvt)
  -- Step 2: Take monotone union as `k → ∞` to bound `P[∃ s > v₁, B ω s > h s + Δ] ≤ p_bound < 1`.
  let E : ℕ → Set Ω := fun k => {ω | ∃ s ∈ Ioo v₁ (v₁ + (k : ℝ) + 1), B ω s > h s + Δ}
  have hE_mono : Monotone E := by
    intro j k hjk ω ⟨s, hs, hgt⟩
    refine ⟨s, ⟨hs.1, ?_⟩, hgt⟩
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith [hs.2]
  have hunion : {ω | ∃ s > v₁, B ω s > h s + Δ} = ⋃ k : ℕ, E k := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion, E]
    constructor
    · rintro ⟨s, hs, hgt⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (s - v₁)
      exact ⟨k, s, ⟨hs, by linarith⟩, hgt⟩
    · rintro ⟨k, s, hs, hgt⟩
      exact ⟨s, hs.1, hgt⟩
  have hP_lt1 : P {ω | ∃ s > v₁, B ω s > h s + Δ} < 1 := by
    have hle : P {ω | ∃ s > v₁, B ω s > h s + Δ} ≤ ENNReal.ofReal p_bound := by
      rw [hunion, hE_mono.measure_iUnion]
      exact iSup_le hstep
    exact lt_of_le_of_lt hle (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hp_bound_lt1)
  -- Step 3: Prove integrability by contradiction using `hKPEF`!
  have hint : IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume := by
    by_contra hdiv
    set ψ : ℝ → ℝ := fun v => h v / Real.sqrt v
    have hψ_cont : ContinuousOn ψ (Ici v₁) := fun v hv =>
      (hh_cont.continuousAt.div (Real.continuous_sqrt.continuousAt)
        (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hv₁ hv)))).continuousWithinAt
    have hio0 := hKPEF.kpef_div_io v₁ hv₁ ψ hψ_cont hψ_pos hψ_mono hdiv
    have hioΔ := hKPEF.bm_shift_io ψ Δ hio0
    have hsub : {ω | ∀ M : ℝ, ∃ v > M, B ω v > Real.sqrt v * ψ v + Δ} ⊆
        {ω | ∃ s > v₁, B ω s > h s + Δ} := by
      intro ω hω
      obtain ⟨v, hv, hgt⟩ := hω v₁
      have hv_pos : 0 < v := lt_trans hv₁ hv
      have hmul : Real.sqrt v * ψ v = h v := mul_div_cancel₀ (h v) (ne_of_gt (Real.sqrt_pos.mpr hv_pos))
      rw [hmul] at hgt
      exact ⟨v, hv, hgt⟩
    have h1_le : (1 : ENNReal) ≤ P {ω | ∃ s > v₁, B ω s > h s + Δ} := by
      rw [← hioΔ]; exact measure_mono hsub
    exact not_lt_of_ge h1_le hP_lt1
  exact ⟨hint, kpef_limsup_ge_one_pos hv₁ h hψ_pos hψ_mono hint⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
