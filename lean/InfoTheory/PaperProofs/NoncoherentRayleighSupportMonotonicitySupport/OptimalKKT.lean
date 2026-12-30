import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.CapacityRegularity

/-!
# Proposition 1 (Parts 2–3) & Theorem 1 (Sufficiency): Supporting Slopes, C¹ Regularity, KKT, and Exact Contact Characterization

Closes Handover Items 1 and 2:
- Supporting slopes of `rayleighCapacity` on `(0, ∞)` and positivity `λ > 0`.
- KKT inequality `D(p_z ‖ f_P) ≤ J + λ / z` for all `z ∈ (0, 1]` with equality on the support
  (proved directly from `finiteMutualInfo_mix_eq` + dominated convergence as `ε ↓ 0`).
- Uniqueness of the supporting slope via `multiplier_unique_from_two_contacts` and `K*(P) ≥ 2`,
  yielding `HasDerivAt rayleighCapacity λ P`, strict antitonicity `StrictAntiOn`, and
  continuity `ContinuousOn (deriv rayleighCapacity) (Ioi 0)`.
- `L_P(z) ≥ 0` on `(0, 1]` with `L_P(r_i) = 0` and `ContactTest` for the actual optimal law `μ_P`.
- **Theorem 1 (Full Equivalence — Necessity & Sufficiency):** A mixture `(a, r)` satisfies
  `ContactTest` at `λ > 0` iff it arises from the unique optimal law `μ_P` at the unique
  `P > 0` with `C'(P) = λ`, with `C(P) = log M - h + λ B` and `K*(P) = m`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Concave Slope Toolkit for `rayleighCapacity` -/

/-- Secant slopes of `rayleighCapacity` are antitone on `[0, ∞)`. -/
lemma rayleighCapacity_secant_anti {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    (rayleighCapacity z - rayleighCapacity y) / (z - y) ≤
      (rayleighCapacity y - rayleighCapacity x) / (y - x) := by
  have hxz : 0 < z - x := by linarith
  have hxy' : 0 < y - x := by linarith
  have hyz' : 0 < z - y := by linarith
  let a := (z - y) / (z - x)
  let b := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg hyz'.le hxz.le
  have hb : 0 ≤ b := div_nonneg hxy'.le hxz.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hxz.ne']; ring
  have hcomb : a * x + b * z = y := by dsimp [a, b]; field_simp [hxz.ne']; ring
  have hconc := rayleighCapacity_concaveOn.2 hx (by linarith : 0 ≤ z) ha hb hab
  simp only [smul_eq_mul, hcomb] at hconc
  rw [div_le_div_iff₀ hyz' hxy']
  have hmul := mul_le_mul_of_nonneg_right hconc hxz.le
  have hlhs : (a * rayleighCapacity x + b * rayleighCapacity z) * (z - x) =
      (z - y) * rayleighCapacity x + (y - x) * rayleighCapacity z := by
    dsimp [a, b]; field_simp [hxz.ne']
  rw [hlhs] at hmul
  nlinarith

/-- Right derivative (supremum of right secant slopes) of `rayleighCapacity` at `P > 0`. -/
noncomputable def capRightSlope (P : ℝ) : ℝ :=
  sSup { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) }

/-- Left derivative (infimum of left secant slopes) of `rayleighCapacity` at `P > 0`. -/
noncomputable def capLeftSlope (P : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) }

lemma capRightSlope_le_capLeftSlope {P : ℝ} (hP : 0 < P) :
    capRightSlope P ≤ capLeftSlope P := by
  have hneR : { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) }.Nonempty :=
    ⟨(rayleighCapacity (P + 1) - rayleighCapacity P) / (P + 1 - P), P + 1, by linarith, rfl⟩
  have hneL : { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) }.Nonempty :=
    ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), 0, le_rfl, hP, rfl⟩
  refine csSup_le hneR ?_
  rintro s ⟨Q₂, hQ₂, rfl⟩
  refine le_csInf hneL ?_
  rintro t ⟨Q₁, hQ₁0, hQ₁P, rfl⟩
  exact rayleighCapacity_secant_anti hQ₁0 hQ₁P hQ₂

lemma capRightSlope_pos {P : ℝ} (hP : 0 < P) : 0 < capRightSlope P := by
  have hneL : { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) }.Nonempty :=
    ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), 0, le_rfl, hP, rfl⟩
  have hbddR : BddAbove { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) } := by
    refine ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), ?_⟩
    rintro s ⟨Q, hQ, rfl⟩
    exact rayleighCapacity_secant_anti le_rfl hP hQ
  have hpos : 0 < (rayleighCapacity (P + 1) - rayleighCapacity P) / (P + 1 - P) :=
    div_pos (sub_pos.mpr (rayleighCapacity_strictMonoOn hP.le (show (0 : ℝ) ≤ P + 1 by linarith) (by linarith))) (by linarith)
  exact lt_of_lt_of_le hpos (le_csSup hbddR ⟨P + 1, by linarith, rfl⟩)

/-- Every `lam ∈ [capRightSlope P, capLeftSlope P]` is a global supporting slope of
`rayleighCapacity` on `[0, ∞)`. -/
lemma isSupportingSlope_of_mem_Icc {P lam : ℝ} (hP : 0 < P)
    (hlo : capRightSlope P ≤ lam) (hhi : lam ≤ capLeftSlope P) :
    ∀ P' ≥ 0, rayleighCapacity P' ≤ rayleighCapacity P + lam * (P' - P) := by
  have hbddR : BddAbove { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) } := by
    refine ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), ?_⟩
    rintro s ⟨Q, hQ, rfl⟩
    exact rayleighCapacity_secant_anti le_rfl hP hQ
  have hbddL : BddBelow { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) } := by
    refine ⟨(rayleighCapacity (P + 1) - rayleighCapacity P) / (P + 1 - P), ?_⟩
    rintro s ⟨Q, hQ0, hQP, rfl⟩
    exact rayleighCapacity_secant_anti hQ0 hQP (by linarith)
  intro P' hP'
  rcases lt_trichotomy P' P with hlt | rfl | hgt
  · have hle : capLeftSlope P ≤ (rayleighCapacity P - rayleighCapacity P') / (P - P') :=
      csInf_le hbddL ⟨P', hP', hlt, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right (hhi.trans hle) (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hle : (rayleighCapacity P' - rayleighCapacity P) / (P' - P) ≤ capRightSlope P :=
      le_csSup hbddR ⟨P', hgt, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right (hle.trans hlo) (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

/-! ### KKT Inequality for the Actual Optimal Law -/

/-- Any supporting slope `lam` of `rayleighCapacity` at `P > 0` satisfies the KKT inequality
`D(p_z ‖ f_P) ≤ J + lam / z` for all `z ∈ (0, 1]`, with equality on every support rate `r_i`. -/
theorem optimal_kkt_of_supporting_slope (opt : CitedOptimalLaw) {P lam : ℝ} (hP : 0 < P)
    (hsupp : ∀ P' ≥ 0, rayleighCapacity P' ≤ rayleighCapacity P + lam * (P' - P)) :
    let μ := (opt.law P hP).toFiniteRateInput
    let J := rayleighCapacity P - lam * (1 + P)
    (∀ z ∈ Ioc (0 : ℝ) 1, klExpToPdf z (finiteOutputPdf μ) ≤ J + lam / z) ∧
    (∀ i : Fin (opt.card P), klExpToPdf (μ.r i) (finiteOutputPdf μ) = J + lam / μ.r i) := by
  intro μ J
  haveI : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  -- Lagrangian optimality over all FiniteRateInputs
  have hlag : ∀ {n : ℕ} [NeZero n] (ν : FiniteRateInput n),
      finiteMutualInfo ν - lam * finiteMeanPower ν ≤ J := by
    intro n _ ν
    let P' := finiteMeanPower ν - 1
    have hP' : 0 ≤ P' := by linarith [finiteMeanPower_ge_one ν]
    have h1 := rayleighCapacity_ge_of_admissible hP' ν (by dsimp [P']; linarith)
    have h2 := hsupp P' hP'
    dsimp [J, P'] at h2 ⊢
    linarith
  -- Step 1: KKT inequality for all z ∈ (0, 1] via mixture (1 - ε) μ + ε δ_z and DCT as ε ↓ 0
  have hkkt_le : ∀ z ∈ Ioc (0 : ℝ) 1, klExpToPdf z (finiteOutputPdf μ) ≤ J + lam / z := by
    intro z hz
    have hz_pos : 0 < z := hz.1
    let δz : FiniteRateInput 1 :=
      { p := fun _ => 1
        r := fun _ => z
        hp_pos := fun _ => one_pos
        hp_sum := by simp
        hr_pos := fun _ => hz_pos
        hr_le_one := fun _ => hz.2 }
    have hpdf_δz : ∀ t, finiteOutputPdf δz t = expChannelPdf z t := fun t => by
      simp [finiteOutputPdf, δz]
    have hpow_δz : finiteMeanPower δz = z⁻¹ := by simp [finiteMeanPower, δz]
    have hmi_δz : finiteMutualInfo δz = 0 := one_point_mutualInfo_zero δz
    -- For every ε ∈ (0, 1), D(p_z ‖ (1 - ε) f + ε p_z) ≤ J + lam / z
    have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        klExpToPdf z (fun t => (1 - ε) * finiteOutputPdf μ t + ε * expChannelPdf z t) ≤ J + lam / z := by
      intro ε hε0 hε1
      let με := mixFiniteRateInput (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1) μ δz
      haveI : NeZero (opt.card P + 1) := ⟨by omega⟩
      have hmix := finiteMutualInfo_mix_eq (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1) μ δz
      have h1sub : 1 - (1 - ε) = ε := by ring
      have hmix' : finiteMutualInfo με = (1 - ε) * finiteMutualInfo μ +
          (1 - ε) * outputPdfKL μ με + ε * outputPdfKL δz με := by
        dsimp only [με] at hmix ⊢
        rw [hmix, hmi_δz]; ring
      have hkl1_nn := outputPdfKL_nonneg μ με
      have hkl2_eq : outputPdfKL δz με =
          klExpToPdf z (fun t => (1 - ε) * finiteOutputPdf μ t + ε * expChannelPdf z t) := by
        unfold outputPdfKL klExpToPdf
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [hpdf_δz t, finiteOutputPdf_mix, h1sub, hpdf_δz t]
      have hpow_eq : finiteMeanPower με = (1 - ε) * (1 + P) + ε * z⁻¹ := by
        rw [finiteMeanPower_mix, h1sub, optimal_meanPower_eq opt hP, hpow_δz]
      have hopt_le := hlag με
      have hI_eq : finiteMutualInfo μ = rayleighCapacity P := (rayleighCapacity_eq_optimal opt hP).symm
      rw [hmix', hkl2_eq, hpow_eq, hI_eq] at hopt_le
      have hmul : ε * klExpToPdf z (fun t => (1 - ε) * finiteOutputPdf μ t + ε * expChannelPdf z t) ≤
          ε * (J + lam / z) := by
        have hnn : 0 ≤ (1 - ε) * outputPdfKL μ με := mul_nonneg (by linarith) hkl1_nn
        dsimp [J] at hopt_le ⊢
        rw [div_eq_mul_inv]
        nlinarith
      exact le_of_mul_le_mul_left hmul hε0
    -- Take ε = 1 / (n + 2) → 0 and apply DCT to ∫ p_z(t) log((1 - ε) f(t) + ε p_z(t)) dt
    let ε_seq : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    have hε_pos : ∀ n, 0 < ε_seq n := fun n => inv_pos.mpr (by positivity)
    have hε_le_half : ∀ n, ε_seq n ≤ 1 / 2 := fun n => by
      dsimp [ε_seq]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_lt1 : ∀ n, ε_seq n < 1 := fun n => lt_of_le_of_lt (hε_le_half n) (by norm_num)
    have hε_tend : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let f_seq : ℕ → ℝ → ℝ := fun n t => (1 - ε_seq n) * finiteOutputPdf μ t + ε_seq n * expChannelPdf z t
    have hf_seq_pos : ∀ n t, 0 < f_seq n t := fun n t =>
      add_pos (mul_pos (by linarith [hε_lt1 n]) (finiteOutputPdf_pos μ t))
        (mul_pos (hε_pos n) (mul_pos hz_pos (Real.exp_pos _)))
    -- Dominated convergence for ∫ p_z(t) log(f_seq n t) dt → ∫ p_z(t) log(f(t)) dt
    have hf0_pos : 0 < finiteOutputPdf μ 0 := finiteOutputPdf_pos μ 0
    let C := |Real.log (finiteOutputPdf μ 0 / 2)|
    let bound : ℝ → ℝ := fun t => expChannelPdf z t * (C + t)
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
      have heq : bound = fun t => (z * C) * Real.exp (-z * t) + z * (Real.exp (-z * t) * t) := by
        ext t; dsimp [bound]; unfold expChannelPdf; ring
      rw [heq]; exact ((integrable_exp_rate hz_pos).const_mul _).add ((integrable_time_exp_rate hz_pos).const_mul _)
    have hdct : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (f_seq n t))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ t))) := by
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        have hm : Measurable (fun t => expChannelPdf z t * Real.log (f_seq n t)) := by
          unfold f_seq finiteOutputPdf expChannelPdf; fun_prop
        exact hm.aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        have hlo : finiteOutputPdf μ 0 / 2 * Real.exp (-t) ≤ f_seq n t := by
          have h1 : 1 / 2 ≤ 1 - ε_seq n := by linarith [hε_le_half n]
          have h2 := finiteOutputPdf_ge_zero_exp μ ht'.le
          have h3 : 0 ≤ ε_seq n * expChannelPdf z t :=
            mul_nonneg (hε_pos n).le (mul_nonneg hz_pos.le (Real.exp_nonneg _))
          have h4 : finiteOutputPdf μ 0 / 2 * Real.exp (-t) ≤ (1 - ε_seq n) * finiteOutputPdf μ t := by
            calc finiteOutputPdf μ 0 / 2 * Real.exp (-t)
                = (1 / 2) * (finiteOutputPdf μ 0 * Real.exp (-t)) := by ring
              _ ≤ (1 - ε_seq n) * finiteOutputPdf μ t :=
                  mul_le_mul h1 h2 (mul_nonneg hf0_pos.le (Real.exp_nonneg _)) (by linarith)
          dsimp [f_seq]; linarith
        have hhi : f_seq n t ≤ 1 := by
          have h1 := finiteOutputPdf_le_one μ ht'.le
          have h2 : expChannelPdf z t ≤ 1 := by
            unfold expChannelPdf
            have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz_pos.le) ht'.le)
            nlinarith [hz.2, Real.exp_pos (-z * t)]
          dsimp [f_seq]; nlinarith [hε_pos n, hε_lt1 n]
        have hlog_lo : Real.log (finiteOutputPdf μ 0 / 2) - t ≤ Real.log (f_seq n t) := by
          have h1 := Real.log_le_log (mul_pos (half_pos hf0_pos) (Real.exp_pos (-t))) hlo
          rw [Real.log_mul (half_pos hf0_pos).ne' (Real.exp_pos (-t)).ne', Real.log_exp] at h1
          linarith
        have hlog_hi : Real.log (f_seq n t) ≤ 0 := Real.log_nonpos (hf_seq_pos n t).le hhi
        have habs : |Real.log (f_seq n t)| ≤ C + t := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log (finiteOutputPdf μ 0 / 2)),
            abs_nonneg (Real.log (finiteOutputPdf μ 0 / 2))]
        dsimp only [bound]; unfold expChannelPdf
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hz_pos.le (Real.exp_nonneg _)), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left habs (mul_nonneg hz_pos.le (Real.exp_nonneg _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hf_tend : Tendsto (fun n => f_seq n t) atTop (𝓝 (finiteOutputPdf μ t)) := by
          have h1 : Tendsto (fun n => (1 - ε_seq n) * finiteOutputPdf μ t) atTop (𝓝 ((1 - 0) * finiteOutputPdf μ t)) :=
            (tendsto_const_nhds.sub hε_tend).mul_const _
          have h2 : Tendsto (fun n => ε_seq n * expChannelPdf z t) atTop (𝓝 (0 * expChannelPdf z t)) :=
            hε_tend.mul_const _
          simpa using h1.add h2
        exact tendsto_const_nhds.mul ((Real.continuousAt_log (finiteOutputPdf_pos μ t).ne').tendsto.comp hf_tend)
    -- Express klExpToPdf z (f_seq n) = log z - 1 - ∫ p_z log(f_seq n)
    have hkl_seq : ∀ n, klExpToPdf z (f_seq n) =
        Real.log z - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (f_seq n t) := by
      intro n
      unfold klExpToPdf
      have hcongr : (fun t => expChannelPdf z t * Real.log (expChannelPdf z t / f_seq n t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) -
            expChannelPdf z t * Real.log (f_seq n t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hp : 0 < expChannelPdf z t := mul_pos hz_pos (Real.exp_pos (-z * t))
        rw [Real.log_div hp.ne' (hf_seq_pos n t).ne',
          show expChannelPdf z t = z * Real.exp (-z * t) from rfl,
          Real.log_mul hz_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have h1 : IntegrableOn (fun t => Real.log z * expChannelPdf z t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log z * expChannelPdf z t) = fun t => (Real.log z * z) * Real.exp (-z * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate hz_pos).const_mul _
      have h2 : IntegrableOn (fun t => z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => z * (expChannelPdf z t * t)) = fun t => (z * z) * (Real.exp (-z * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate hz_pos).const_mul _
      have h3 : IntegrableOn (fun t => expChannelPdf z t * Real.log (f_seq n t)) (Ioi (0 : ℝ)) := by
        have hm : Measurable (fun t => expChannelPdf z t * Real.log (f_seq n t)) := by
          unfold f_seq finiteOutputPdf expChannelPdf; fun_prop
        refine hbound_int.mono' hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        have hlo : finiteOutputPdf μ 0 / 2 * Real.exp (-t) ≤ f_seq n t := by
          have h1' : 1 / 2 ≤ 1 - ε_seq n := by linarith [hε_le_half n]
          have h2' := finiteOutputPdf_ge_zero_exp μ ht'.le
          have h3' : 0 ≤ ε_seq n * expChannelPdf z t :=
            mul_nonneg (hε_pos n).le (mul_nonneg hz_pos.le (Real.exp_nonneg _))
          have h4' : finiteOutputPdf μ 0 / 2 * Real.exp (-t) ≤ (1 - ε_seq n) * finiteOutputPdf μ t := by
            calc finiteOutputPdf μ 0 / 2 * Real.exp (-t)
                = (1 / 2) * (finiteOutputPdf μ 0 * Real.exp (-t)) := by ring
              _ ≤ (1 - ε_seq n) * finiteOutputPdf μ t :=
                  mul_le_mul h1' h2' (mul_nonneg hf0_pos.le (Real.exp_nonneg _)) (by linarith)
          dsimp [f_seq]; linarith
        have hhi : f_seq n t ≤ 1 := by
          have h1' := finiteOutputPdf_le_one μ ht'.le
          have h2' : expChannelPdf z t ≤ 1 := by
            unfold expChannelPdf
            have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz_pos.le) ht'.le)
            nlinarith [hz.2, Real.exp_pos (-z * t)]
          dsimp [f_seq]; nlinarith [hε_pos n, hε_lt1 n]
        have hlog_lo : Real.log (finiteOutputPdf μ 0 / 2) - t ≤ Real.log (f_seq n t) := by
          have h1' := Real.log_le_log (mul_pos (half_pos hf0_pos) (Real.exp_pos (-t))) hlo
          rw [Real.log_mul (half_pos hf0_pos).ne' (Real.exp_pos (-t)).ne', Real.log_exp] at h1'
          linarith
        have hlog_hi : Real.log (f_seq n t) ≤ 0 := Real.log_nonpos (hf_seq_pos n t).le hhi
        have habs : |Real.log (f_seq n t)| ≤ C + t := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log (finiteOutputPdf μ 0 / 2)),
            abs_nonneg (Real.log (finiteOutputPdf μ 0 / 2))]
        dsimp only [bound]; unfold expChannelPdf
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hz_pos.le (Real.exp_nonneg _)), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left habs (mul_nonneg hz_pos.le (Real.exp_nonneg _))
      have h12 : IntegrableOn (fun t => Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) :=
        h1.sub h2
      rw [integral_congr_ae hcongr, integral_sub h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_expChannelPdf hz_pos,
        integral_t_mul_expChannelPdf hz_pos, mul_one, mul_inv_cancel₀ hz_pos.ne']
    have hkl_lim : klExpToPdf z (finiteOutputPdf μ) =
        Real.log z - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ t) := by
      unfold klExpToPdf
      have hcongr : (fun t => expChannelPdf z t * Real.log (expChannelPdf z t / finiteOutputPdf μ t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) -
            expChannelPdf z t * Real.log (finiteOutputPdf μ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hp : 0 < expChannelPdf z t := mul_pos hz_pos (Real.exp_pos (-z * t))
        rw [Real.log_div hp.ne' (finiteOutputPdf_pos μ t).ne',
          show expChannelPdf z t = z * Real.exp (-z * t) from rfl,
          Real.log_mul hz_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have h1 : IntegrableOn (fun t => Real.log z * expChannelPdf z t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log z * expChannelPdf z t) = fun t => (Real.log z * z) * Real.exp (-z * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate hz_pos).const_mul _
      have h2 : IntegrableOn (fun t => z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => z * (expChannelPdf z t * t)) = fun t => (z * z) * (Real.exp (-z * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate hz_pos).const_mul _
      have h12 : IntegrableOn (fun t => Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) :=
        h1.sub h2
      rw [integral_congr_ae hcongr, integral_sub h12 (integrable_expChannelPdf_mul_log_finiteOutputPdf μ hz_pos),
        integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_expChannelPdf hz_pos,
        integral_t_mul_expChannelPdf hz_pos, mul_one, mul_inv_cancel₀ hz_pos.ne']
    have hkl_tend : Tendsto (fun n => klExpToPdf z (f_seq n)) atTop (𝓝 (klExpToPdf z (finiteOutputPdf μ))) := by
      simp_rw [hkl_seq]; rw [hkl_lim]; exact tendsto_const_nhds.sub hdct
    exact le_of_tendsto hkl_tend (Eventually.of_forall fun n => hε_bound (ε_seq n) (hε_pos n) (hε_lt1 n))
  -- Step 2: Equality on support rates r_i
  refine ⟨hkkt_le, fun i => ?_⟩
  have hsum_zero : ∑ j : Fin (opt.card P), μ.p j * (J + lam / μ.r j - klExpToPdf (μ.r j) (finiteOutputPdf μ)) = 0 := by
    have hexp : ∑ j : Fin (opt.card P), μ.p j * (J + lam / μ.r j - klExpToPdf (μ.r j) (finiteOutputPdf μ)) =
        J * (∑ j, μ.p j) + lam * (∑ j, μ.p j / μ.r j) - ∑ j, μ.p j * klExpToPdf (μ.r j) (finiteOutputPdf μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, μ.hp_sum, mul_one]
    change J + lam * finiteMeanPower μ - finiteMutualInfo μ = 0
    rw [optimal_meanPower_eq opt hP, ← rayleighCapacity_eq_optimal opt hP]
    dsimp [J]; ring
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (opt.card P))),
      0 ≤ μ.p j * (J + lam / μ.r j - klExpToPdf (μ.r j) (finiteOutputPdf μ)) := fun j _ =>
    mul_nonneg (μ.hp_pos j).le (sub_nonneg.mpr (hkkt_le (μ.r j) ⟨μ.hr_pos j, μ.hr_le_one j⟩))
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero i (Finset.mem_univ i)
  have hsub0 : J + lam / μ.r i - klExpToPdf (μ.r i) (finiteOutputPdf μ) = 0 :=
    (mul_eq_zero.mp hi0).resolve_left (μ.hp_pos i).ne'
  linarith

/-! ### C¹ Regularity, Strict Antitonicity, and Continuity of `C'(P)` -/

/-- For every `P > 0`, the right and left derivatives of `rayleighCapacity` coincide. -/
theorem capRightSlope_eq_capLeftSlope (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    capRightSlope P = capLeftSlope P := by
  have hle := capRightSlope_le_capLeftSlope hP
  have hkktR := (optimal_kkt_of_supporting_slope opt hP
    (isSupportingSlope_of_mem_Icc hP le_rfl hle)).2
  have hkktL := (optimal_kkt_of_supporting_slope opt hP
    (isSupportingSlope_of_mem_Icc hP hle le_rfl)).2
  have hge2 := optimal_card_ge_two opt hP
  let i0 : Fin (opt.card P) := ⟨0, by omega⟩
  let i1 : Fin (opt.card P) := ⟨1, by omega⟩
  have hne : (opt.law P hP).r i0 ≠ (opt.law P hP).r i1 :=
    ((opt.law P hP).hr_anti (show i0 < i1 by simp [i0, i1, Fin.lt_def])).ne'
  exact (multiplier_unique_from_two_contacts hne ((opt.law P hP).hr_pos i0)
    ((opt.law P hP).hr_pos i1) (hkktR i0) (hkktR i1) (hkktL i0) (hkktL i1)).1

/-- **Proposition 1 (Part 2, differentiability of `C(P)`):**
For every `P > 0`, `rayleighCapacity` is differentiable at `P` with derivative `capRightSlope P > 0`. -/
theorem hasDerivAt_rayleighCapacity (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    HasDerivAt rayleighCapacity (capRightSlope P) P := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hRL := capRightSlope_eq_capLeftSlope opt hP
  have hneR : { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) }.Nonempty :=
    ⟨(rayleighCapacity (P + 1) - rayleighCapacity P) / (P + 1 - P), P + 1, by linarith, rfl⟩
  have hneL : { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) }.Nonempty :=
    ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), 0, le_rfl, hP, rfl⟩
  obtain ⟨sR, ⟨Q₂, hQ₂, rfl⟩, hsR⟩ := exists_lt_of_lt_csSup hneR (by linarith : capRightSlope P - ε < capRightSlope P)
  obtain ⟨sL, ⟨Q₁, hQ₁0, hQ₁P, rfl⟩, hsL⟩ := exists_lt_of_csInf_lt hneL (by linarith : capLeftSlope P < capLeftSlope P + ε)
  have hbddR : BddAbove { s : ℝ | ∃ Q : ℝ, P < Q ∧ s = (rayleighCapacity Q - rayleighCapacity P) / (Q - P) } := by
    refine ⟨(rayleighCapacity P - rayleighCapacity 0) / (P - 0), ?_⟩
    rintro s ⟨Q, hQ, rfl⟩; exact rayleighCapacity_secant_anti le_rfl hP hQ
  have hbddL : BddBelow { s : ℝ | ∃ Q : ℝ, 0 ≤ Q ∧ Q < P ∧ s = (rayleighCapacity P - rayleighCapacity Q) / (P - Q) } := by
    refine ⟨(rayleighCapacity (P + 1) - rayleighCapacity P) / (P + 1 - P), ?_⟩
    rintro s ⟨Q, hQ0, hQP, rfl⟩; exact rayleighCapacity_secant_anti hQ0 hQP (by linarith)
  let δ := min (P - Q₁) (Q₂ - P)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht ht0 => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at ht
  have hne0 : t ≠ 0 := ht0
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  rcases lt_or_gt_of_ne hne0 with ht_neg | ht_pos
  · have hQ1_lt : Q₁ < P + t := by have : δ ≤ P - Q₁ := min_le_left _ _; linarith
    have h1 : (rayleighCapacity (P + t) - rayleighCapacity P) / t =
        (rayleighCapacity P - rayleighCapacity (P + t)) / (P - (P + t)) := by
      have hne_sub : P - (P + t) ≠ 0 := by linarith
      field_simp [ht0, hne_sub]; ring
    rw [h1]
    have hlo : capLeftSlope P ≤ (rayleighCapacity P - rayleighCapacity (P + t)) / (P - (P + t)) :=
      csInf_le hbddL ⟨P + t, by linarith, by linarith, rfl⟩
    have hhi : (rayleighCapacity P - rayleighCapacity (P + t)) / (P - (P + t)) ≤
        (rayleighCapacity P - rayleighCapacity Q₁) / (P - Q₁) := by
      -- Secant on [Q₁, P] vs [P+t, P]: by secant_anti on Q₁ < P+t < P
      have hsec := rayleighCapacity_secant_anti hQ₁0 hQ1_lt (by linarith : P + t < P)
      -- Wait: secant on [P+t, P] ≤ secant on [Q₁, P+t], so secant on [P+t, P] ≤ secant on [Q₁, P]!
      have hconc := rayleighCapacity_concaveOn.2 hQ₁0 hP.le
        (div_nonneg (by linarith : 0 ≤ P - (P + t)) (by linarith : 0 ≤ P - Q₁))
        (div_nonneg (by linarith : 0 ≤ P + t - Q₁) (by linarith : 0 ≤ P - Q₁))
        (by field_simp [show P - Q₁ ≠ 0 by linarith]; ring)
      simp only [smul_eq_mul] at hconc
      have hcomb : (P - (P + t)) / (P - Q₁) * Q₁ + (P + t - Q₁) / (P - Q₁) * P = P + t := by
        field_simp [show P - Q₁ ≠ 0 by linarith]; ring
      rw [hcomb] at hconc
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hconc (by linarith : 0 ≤ P - Q₁)
      have hlhs : ((P - (P + t)) / (P - Q₁) * rayleighCapacity Q₁ +
          (P + t - Q₁) / (P - Q₁) * rayleighCapacity P) * (P - Q₁) =
          (P - (P + t)) * rayleighCapacity Q₁ + (P + t - Q₁) * rayleighCapacity P := by
        field_simp [show P - Q₁ ≠ 0 by linarith]
      rw [hlhs] at hmul
      nlinarith
    rw [abs_lt]; constructor <;> linarith
  · have hlt_Q2 : P + t < Q₂ := by have : δ ≤ Q₂ - P := min_le_right _ _; linarith
    have hhi : (rayleighCapacity (P + t) - rayleighCapacity P) / t ≤ capRightSlope P :=
      le_csSup hbddR ⟨P + t, by linarith, by ring_nf⟩
    have hlo : (rayleighCapacity Q₂ - rayleighCapacity P) / (Q₂ - P) ≤
        (rayleighCapacity (P + t) - rayleighCapacity P) / t := by
      have hconc := rayleighCapacity_concaveOn.2 hP.le (by linarith : 0 ≤ Q₂)
        (div_nonneg (by linarith : 0 ≤ Q₂ - (P + t)) (by linarith : 0 ≤ Q₂ - P))
        (div_nonneg ht_pos.le (by linarith : 0 ≤ Q₂ - P))
        (by field_simp [show Q₂ - P ≠ 0 by linarith]; ring)
      simp only [smul_eq_mul] at hconc
      have hcomb : (Q₂ - (P + t)) / (Q₂ - P) * P + t / (Q₂ - P) * Q₂ = P + t := by
        field_simp [show Q₂ - P ≠ 0 by linarith]; ring
      rw [hcomb] at hconc
      rw [div_le_div_iff₀ (by linarith) ht_pos]
      have hmul := mul_le_mul_of_nonneg_right hconc (by linarith : 0 ≤ Q₂ - P)
      have hlhs : ((Q₂ - (P + t)) / (Q₂ - P) * rayleighCapacity P +
          t / (Q₂ - P) * rayleighCapacity Q₂) * (Q₂ - P) =
          (Q₂ - (P + t)) * rayleighCapacity P + t * rayleighCapacity Q₂ := by
        field_simp [show Q₂ - P ≠ 0 by linarith]
      rw [hlhs] at hmul
      nlinarith
    rw [abs_lt]; constructor <;> linarith

theorem deriv_rayleighCapacity_eq (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    deriv rayleighCapacity P = capRightSlope P :=
  (hasDerivAt_rayleighCapacity opt hP).deriv

theorem deriv_rayleighCapacity_pos (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    0 < deriv rayleighCapacity P := by
  rw [deriv_rayleighCapacity_eq opt hP]; exact capRightSlope_pos hP

/-- **Proposition 1 (Part 2, supporting-slope inequality for `C'(P)`):**
For all `P > 0` and `P' ≥ 0`, `C(P') ≤ C(P) + C'(P) * (P' - P)` (strict if `P' > 0` and `P' ≠ P`). -/
theorem rayleighCapacity_le_tangent (opt : CitedOptimalLaw) {P P' : ℝ} (hP : 0 < P) (hP' : 0 ≤ P') :
    rayleighCapacity P' ≤ rayleighCapacity P + deriv rayleighCapacity P * (P' - P) := by
  rw [deriv_rayleighCapacity_eq opt hP]
  exact isSupportingSlope_of_mem_Icc hP le_rfl (capRightSlope_le_capLeftSlope hP) P' hP'

theorem rayleighCapacity_lt_tangent (opt : CitedOptimalLaw) {P P' : ℝ} (hP : 0 < P) (hP' : 0 < P')
    (hne : P' ≠ P) :
    rayleighCapacity P' < rayleighCapacity P + deriv rayleighCapacity P * (P' - P) := by
  let M := (P + P') / 2
  have hM : 0 < M := by dsimp [M]; linarith
  have hstrict := (rayleighCapacity_strictConcaveOn opt).2 hP hP' hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) * P + (1 / 2 : ℝ) * P' = M := by dsimp [M]; ring
  simp only [smul_eq_mul, hcomb] at hstrict
  have htan := rayleighCapacity_le_tangent opt hP hM.le
  dsimp [M] at htan
  linarith

/-- **Proposition 1 (Part 2, strict antitonicity of `C'(P)`):**
`P ↦ C'(P)` is strictly decreasing on `(0, ∞)`. -/
theorem deriv_rayleighCapacity_strictAntiOn (opt : CitedOptimalLaw) :
    StrictAntiOn (deriv rayleighCapacity) (Ioi (0 : ℝ)) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have h1 := rayleighCapacity_lt_tangent opt hP₁ hP₂ hlt.ne'
  have h2 := rayleighCapacity_lt_tangent opt hP₂ hP₁ hlt.ne
  nlinarith

/-- **Proposition 1 (Part 2, continuity of `C'(P)`):**
`P ↦ C'(P)` is continuous on `(0, ∞)` (hence `C` is `C¹` on `(0, ∞)`). -/
theorem continuousOn_deriv_rayleighCapacity (opt : CitedOptimalLaw) :
    ContinuousOn (deriv rayleighCapacity) (Ioi (0 : ℝ)) := by
  intro P hP
  refine ContinuousWithinAt.mono ?_ subset_rfl
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hP)]
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Since C' is strictly decreasing on (0, ∞), it suffices to find δ > 0 with
  -- C'(P - δ) < C'(P) + ε and C'(P) - ε < C'(P + δ).
  -- From HasDerivAt at P: there is δ₁ ∈ (0, P/2) such that for 0 < h ≤ δ₁,
  -- (C(P) - C(P - h))/h < C'(P) + ε/2, and for P - h/2 ∈ (P - h, P),
  -- C'(P - h/2) ≤ (C(P - h/2) - C(P - h)) / (h/2) ≤ (C(P) - C(P - h))/h?
  -- Wait: by rayleighCapacity_le_tangent at P - h/2 evaluated at P - h:
  -- C(P - h) ≤ C(P - h/2) + C'(P - h/2) * (-h/2) => C'(P - h/2) ≤ (C(P - h/2) - C(P - h)) / (h/2)
  -- AND by secant_anti on P - h < P - h/2 < P, wait: (C(P) - C(P-h/2))/(h/2) ≤ (C(P-h/2) - C(P-h))/(h/2)!
  -- Opposite direction! Instead: C(P - h) ≤ C(P) - C'(P - h)... no:
  -- C'(P - h/2) ≤ (C(P - h/2) - C(P - h))/(h/2), and what bounds (C(P - h/2) - C(P - h))/(h/2)?
  -- Just use C(P - h) + C'(P - h/2) * (h/2) ≤ C(P - h/2) ≤ C(P) - C'(P) * (h/2) (tangent at P)!
  -- Thus C'(P - h/2) * (h/2) ≤ (C(P) - C(P - h)) - C'(P) * (h/2), i.e.,
  -- C'(P - h/2) ≤ 2 * (C(P) - C(P - h)) / h - C'(P) < 2 * (C'(P) + ε/2) - C'(P) = C'(P) + ε!!
  -- BRILLIANT!!
  have hd := hasDerivAt_rayleighCapacity opt hP
  rw [← deriv_rayleighCapacity_eq opt hP] at hd
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hd
  have hev := hd (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_prop⟩ := hev
  let h := min (r / 2) (P / 2)
  have hh_pos : 0 < h := lt_min (half_pos hr) (half_pos hP)
  have hh_lt_r : h < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hh_lt_P : h < P := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hP)
  -- Left bound: C'(P - h/2) < C'(P) + ε
  have hleft : deriv rayleighCapacity (P - h / 2) < deriv rayleighCapacity P + ε := by
    have hPh_pos : 0 < P - h := by linarith
    have hPh2_pos : 0 < P - h / 2 := by linarith
    have h1 := rayleighCapacity_le_tangent opt hPh2_pos hPh_pos.le
    have h2 := rayleighCapacity_le_tangent opt hP hPh2_pos.le
    have hslope := hr_prop (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]; exact hh_lt_r)
      (neg_ne_zero.mpr hh_pos.ne')
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, abs_lt] at hslope
    have hdiv : (rayleighCapacity (P + -h) - rayleighCapacity P) / -h =
        (rayleighCapacity P - rayleighCapacity (P - h)) / h := by
      rw [sub_eq_add_neg]; field_simp [hh_pos.ne']; ring
    rw [hdiv] at hslope
    have hslope2 : (rayleighCapacity P - rayleighCapacity (P - h)) / h < deriv rayleighCapacity P + ε / 2 := by
      linarith [hslope.2]
    have hmul : rayleighCapacity P - rayleighCapacity (P - h) < (deriv rayleighCapacity P + ε / 2) * h :=
      (div_lt_iff₀ hh_pos).mp hslope2
    nlinarith
  -- Right bound: C'(P) - ε < C'(P + h/2)
  have hright : deriv rayleighCapacity P - ε < deriv rayleighCapacity (P + h / 2) := by
    have hPh_pos : 0 < P + h := by linarith
    have hPh2_pos : 0 < P + h / 2 := by linarith
    have h1 := rayleighCapacity_le_tangent opt hPh2_pos hPh_pos.le
    have h2 := rayleighCapacity_le_tangent opt hP hPh2_pos.le
    have hslope := hr_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt_r) hh_pos.ne'
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, abs_lt] at hslope
    have hslope1 : deriv rayleighCapacity P - ε / 2 < (rayleighCapacity (P + h) - rayleighCapacity P) / h := by
      linarith [hslope.1]
    have hmul : (deriv rayleighCapacity P - ε / 2) * h < rayleighCapacity (P + h) - rayleighCapacity P :=
      (lt_div_iff₀ hh_pos).mp hslope1
    nlinarith
  refine ⟨h / 2, half_pos hh_pos, fun Q hQ => ?_⟩
  rw [Real.dist_eq, abs_lt] at hQ ⊢
  have hQ_pos : 0 < Q := by linarith
  have hQ1 : P - h / 2 < Q := by linarith [hQ.1]
  have hQ2 : Q < P + h / 2 := by linarith [hQ.2]
  have h1 : deriv rayleighCapacity Q < deriv rayleighCapacity (P - h / 2) :=
    deriv_rayleighCapacity_strictAntiOn opt (show (0 : ℝ) < P - h / 2 by linarith) hQ_pos hQ1
  have h2 : deriv rayleighCapacity (P + h / 2) < deriv rayleighCapacity Q :=
    deriv_rayleighCapacity_strictAntiOn opt hQ_pos (show (0 : ℝ) < P + h / 2 by linarith) hQ2
  constructor <;> linarith

/-! ### Optimal Contact Objects (`J`, `M`, `a`, `L`) and Proposition 1 Part 3 -/

/-- Dual potential `J(λ) = C(P) - λ (1 + P)` at the optimal power `P > 0`. -/
noncomputable def optDualJ (opt : CitedOptimalLaw) (P : ℝ) : ℝ :=
  rayleighCapacity P - deriv rayleighCapacity P * (1 + P)

/-- Scale factor `M(P) = exp(h + J)` at power `P > 0`. -/
noncomputable def optScaleM (opt : CitedOptimalLaw) (P : ℝ) : ℝ :=
  Real.exp (rayleighH + optDualJ opt P)

/-- Unnormalized mixture coefficients `a_i(P) = M(P) * p_i(P) * r_i(P)` at power `P > 0`. -/
noncomputable def optCoeffs (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) : Fin (opt.card P) → ℝ :=
  fun i => optScaleM opt P * ((opt.law P hP).p i * (opt.law P hP).r i)

lemma optCoeffs_pos (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) (i : Fin (opt.card P)) :
    0 < optCoeffs opt hP i :=
  mul_pos (Real.exp_pos _) (mul_pos ((opt.law P hP).hp_pos i) ((opt.law P hP).hr_pos i))

/-- **Proposition 1 (Part 3, KKT Laplace nonnegativity for the actual optimal law):**
For every `P > 0`, `L_P(z) ≥ 0` on `(0, 1]` with `L_P(r_i) = 0` for all `i`, and hence
`ContactTest` holds for `(optCoeffs opt hP, (opt.law P hP).r)` at `λ = C'(P)`. -/
theorem optimal_contactLaplace_kkt (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    (∀ z ∈ Ioc (0 : ℝ) 1,
      0 ≤ contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) z) ∧
    (∀ i : Fin (opt.card P),
      contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) ((opt.law P hP).r i) = 0) ∧
    ContactTest (optimal_card_ge_two opt hP) (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) := by
  haveI : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  have hkkt := optimal_kkt_of_supporting_slope opt hP
    (fun P' hP' => rayleighCapacity_le_tangent opt hP hP')
  have hL_nn : ∀ z ∈ Ioc (0 : ℝ) 1,
      0 ≤ contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) z := by
    intro z hz
    have hid := (kkt_laplace_identity (opt.law P hP).toFiniteRateInput (optDualJ opt P)
      (deriv rayleighCapacity P) hz.1).1
    have hle := hkkt.1 z hz
    have hmul : 0 ≤ z * contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) z := by
      change 0 ≤ z * contactLaplace (fun i => Real.exp (rayleighH + optDualJ opt P) *
        ((opt.law P hP).p i * (opt.law P hP).r i)) (opt.law P hP).r (deriv rayleighCapacity P) z
      rw [hid]; dsimp [optDualJ] at *; linarith
    exact nonneg_of_mul_nonneg_right hmul hz.1
  have hL_zero : ∀ i : Fin (opt.card P),
      contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) ((opt.law P hP).r i) = 0 := by
    intro i
    have hri_pos := (opt.law P hP).hr_pos i
    have hid := (kkt_laplace_identity (opt.law P hP).toFiniteRateInput (optDualJ opt P)
      (deriv rayleighCapacity P) hri_pos).1
    have heq := hkkt.2 i
    have hmul : (opt.law P hP).r i *
        contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) ((opt.law P hP).r i) = 0 := by
      change (opt.law P hP).r i * contactLaplace (fun i => Real.exp (rayleighH + optDualJ opt P) *
        ((opt.law P hP).p i * (opt.law P hP).r i)) (opt.law P hP).r (deriv rayleighCapacity P) ((opt.law P hP).r i) = 0
      rw [hid]; dsimp [optDualJ] at *; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hri_pos.ne'
  refine ⟨hL_nn, hL_zero, ?_⟩
  exact contactTest_of_kkt (optimal_card_ge_two opt hP) (optCoeffs_pos opt hP)
    (opt.law P hP).hr_anti ((opt.law P hP).hr_zero_atom (opt.card_pos hP))
    (opt.law P hP).hr_pos hL_nn hL_zero

/-! ### Item 2: Theorem 1 Full Sufficiency (`λ = C'(P)`, Unique `P`, Capacity Formula) -/

/-- **Theorem 1 (Full Sufficiency for Actual `C(P)` and `μ_P`):**
Given `λ > 0`, `m ≥ 2`, and an ordered positive mixture `(a, r)` with `r₀ = 1` satisfying
`ContactTest hm a r lam`, set `M = ∑ a_i / r_i`, `p_i = a_i / (M r_i)`, `B = ∑ p_i / r_i`,
and `P = B - 1`. Then:
1. `0 < P` and `P` is the unique power in `(0, ∞)` with `C'(P) = λ`;
2. `C(P) = log M - h + λ B`;
3. `K*(P) = m`, and `μ_P` has rates `r` and probabilities `p`. -/
theorem contact_sufficiency_actual (opt : CitedOptimalLaw) {m : ℕ} (hm : 2 ≤ m)
    {a r : Fin m → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ i, 0 < a i) (hr_anti : StrictAnti r) (hr0 : r ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r i) (hct : ContactTest hm a r lam) :
    let M := ∑ i, a i / r i
    let p : Fin m → ℝ := fun i => a i / (M * r i)
    let B := ∑ i, p i / r i
    let P := B - 1
    ∃ hP : 0 < P,
      deriv rayleighCapacity P = lam ∧
      (∀ P' > 0, deriv rayleighCapacity P' = lam → P' = P) ∧
      rayleighCapacity P = Real.log M - rayleighH + lam * B ∧
      ∃ hcard : m = opt.card P,
        (∀ i : Fin m, r i = (opt.law P hP).r (i.cast hcard)) ∧
        (∀ i : Fin m, p i = (opt.law P hP).p (i.cast hcard)) := by
  intro M p B P
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨μ, hμ_r, hμ_p, hμ_eq, hμ_max⟩ := contact_sufficiency_global_opt hm ha hr_anti hr0 hr_pos hct
  have hB_eq : finiteMeanPower μ = B := by
    unfold finiteMeanPower; refine Finset.sum_congr rfl fun i _ => by rw [hμ_p i, hμ_r i]
  have hP_pos : 0 < P := by
    -- B = ∑ p_i / r_i > ∑ p_i = 1 because r 1 < r 0 = 1 and p 1 > 0
    have h1_lt : r ⟨1, by omega⟩ < 1 := by
      rw [← hr0]; exact hr_anti (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    have hgt1 : 1 < finiteMeanPower μ := by
      unfold finiteMeanPower
      calc (1 : ℝ) = ∑ i, μ.p i := μ.hp_sum.symm
        _ < ∑ i, μ.p i / μ.r i := by
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
            · rw [le_div_iff₀ (μ.hr_pos i)]; nlinarith [μ.hp_pos i, μ.hr_le_one i]
            · rw [lt_div_iff₀ (μ.hr_pos _), hμ_r]; nlinarith [μ.hp_pos ⟨1, by omega⟩]
    dsimp [P]; linarith
  -- Show rayleighCapacity P = finiteMutualInfo μ = log M - h + lam * B
  have hC_eq : rayleighCapacity P = Real.log M - rayleighH + lam * B := by
    have h1 : finiteMutualInfo μ ≤ rayleighCapacity P :=
      rayleighCapacity_ge_of_admissible hP_pos.le μ (by rw [hB_eq]; dsimp [P]; linarith)
    have h2 : rayleighCapacity P ≤ Real.log M - rayleighH + lam * B := by
      refine csSup_le (achievableFiniteMI_nonempty hP_pos.le) ?_
      rintro y ⟨n, hn, ν, hpow, rfl⟩
      have hmax := hμ_max n ν
      have hpow' : finiteMeanPower ν ≤ B := by dsimp [P] at hpow; linarith
      dsimp [M] at *
      nlinarith
    rw [hB_eq] at hμ_eq; dsimp [M] at *
    linarith
  -- Show lam is a supporting slope at P, hence deriv rayleighCapacity P = lam
  have hsupp : ∀ P' ≥ 0, rayleighCapacity P' ≤ rayleighCapacity P + lam * (P' - P) := by
    intro P' hP'
    refine csSup_le (achievableFiniteMI_nonempty hP') ?_
    rintro y ⟨n, hn, ν, hpow, rfl⟩
    have hmax := hμ_max n ν
    rw [hC_eq]; dsimp [P] at *; nlinarith
  have hderiv_eq : deriv rayleighCapacity P = lam := by
    -- By optimal_kkt_of_supporting_slope at P, both deriv C(P) and lam satisfy the KKT equalities
    -- at the two distinct support points r₀ = 1 > r₁ of μ_P!
    have h1 := (optimal_kkt_of_supporting_slope opt hP_pos
      (fun P' hP' => rayleighCapacity_le_tangent opt hP_pos hP')).2
    have h2 := (optimal_kkt_of_supporting_slope opt hP_pos hsupp).2
    have hge2 := optimal_card_ge_two opt hP_pos
    let i0 : Fin (opt.card P) := ⟨0, by omega⟩
    let i1 : Fin (opt.card P) := ⟨1, by omega⟩
    have hne : (opt.law P hP_pos).r i0 ≠ (opt.law P hP_pos).r i1 :=
      ((opt.law P hP_pos).hr_anti (show i0 < i1 by simp [i0, i1, Fin.lt_def])).ne'
    exact (multiplier_unique_from_two_contacts hne ((opt.law P hP_pos).hr_pos i0)
      ((opt.law P hP_pos).hr_pos i1) (h1 i0) (h1 i1) (h2 i0) (h2 i1)).1
  have huniq_P : ∀ P' > 0, deriv rayleighCapacity P' = lam → P' = P := by
    intro P' hP' hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hEq (ne_of_gt (hderiv_eq ▸ deriv_rayleighCapacity_strictAntiOn opt hP' hP_pos hlt))
    · exact absurd hEq (ne_of_lt (hderiv_eq ▸ deriv_rayleighCapacity_strictAntiOn opt hP_pos hP' hgt))
  -- Build OrderedFiniteRateInput from μ and apply optimal_law_unique
  let μ_ord : OrderedFiniteRateInput m :=
    { toFiniteRateInput := μ
      hr_anti := fun i j hij => by rw [hμ_r i, hμ_r j]; exact hr_anti hij
      hr_zero_atom := fun _ => by rw [hμ_r]; exact hr0 }
  obtain ⟨hcard, hr_eq, hp_eq⟩ := optimal_law_unique opt hP_pos (by omega) μ_ord
    (by change finiteMeanPower μ ≤ 1 + P; rw [hB_eq]; dsimp [P]; linarith)
    (by change finiteMutualInfo μ = rayleighCapacity P; rw [hC_eq, ← hB_eq]; dsimp [M] at *; linarith)
  refine ⟨hP_pos, hderiv_eq, huniq_P, hC_eq, hcard, ?_, ?_⟩
  · intro i; rw [← hμ_r i]; exact hr_eq i
  · intro i; change a i / (M * r i) = _; dsimp [M]; rw [← hμ_p i]; exact hp_eq i

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
