/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundDeconv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessMain

/-!
# Reference Deconvolution Bound, Atom-Mass Upper Bound, and Subinterval Mass Lower Bound

Provides the three shared quantitative lemmas for Theorem 3 (`thm:a23-lower`) and
Corollary 1 (`cor:tradeoff`) of `paper/poisson-channel-support-bounds/main.tex`:
1. `reference_deconv_integral_le`: for `z ∈ [√B, √(3B)]`,
   `∫_{Icc lam₀ B} (H_{τ,σ}(r(u) - z) + H_{τ,σ}(-r(u) - z)) dρ(u) ≤ (cStar + δ) * (π / τ) + 2200 / (τ^2 √B)`.
2. `deconv_atom_mass_bound`: pairing `K_{τ,σ}(· - z)` with `G = φ * (ρ̃_B - ṽ')` yields an
   explicit upper bound on the rescaled atom mass `v'({u})` in terms of `reference_deconv_integral`,
   the local `L²` norm of `G` on `[z - W, z + W]`, and the global `L∞` bound on `G`.
3. `subinterval_mass_lower_bound`: for any `1/4 ≤ a < b ≤ 3/4` and `δ > 0`,
   `((2 √b - 2 √a) * cStar - δ) * √B ≤ ∑_{u'_i ∈ [a B, b B]} e^{C_A} w'_i`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Reference Deconvolution Integral Upper Bound -/

/-- Elementary tail bound on the Fejér kernel: `fejerH τ t ≤ 1 / (τ^2 * t^2)` for `τ > 0`, `t ≠ 0`. -/
lemma fejerH_le_inv_sq {τ t : ℝ} (hτ : 0 < τ) (ht : t ≠ 0) :
    fejerH τ t ≤ 1 / (τ ^ 2 * t ^ 2) := by
  unfold fejerH
  rw [if_neg ht, div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)

/-- **Reference Deconvolution Integral Upper Bound:**
    Fix `lam₀ ≥ 0`, `hρ : DigammaInfDivInput`, and `δ > 0`. There exists `B₁ ≥ 100` such that
    for all `B ≥ B₁`, `z ∈ [√B, √(3 B)]`, `τ > 0`, and `σ > 1`,
    `∫ u in Icc lam₀ B, (fejerH τ (rootCoord u - z) * exp(-(rootCoord u - z)^2 / (2 σ^2)) +
      fejerH τ (-rootCoord u - z) * exp(-(-rootCoord u - z)^2 / (2 σ^2))) ∂(digammaMeasure hρ)`
    `≤ (cStar + δ) * (Real.pi / τ) + 2200 / (τ ^ 2 * Real.sqrt B)`. -/
theorem reference_deconv_integral_le (hρ : DigammaInfDivInput) {lam₀ δ : ℝ}
    (hlam : 0 ≤ lam₀) (hδ : 0 < δ) :
    ∃ B₁ : ℝ, max 100 (16 * lam₀ + 16) ≤ B₁ ∧
      ∀ {B z τ σ : ℝ}, B₁ ≤ B → Real.sqrt B ≤ z → z ≤ Real.sqrt (3 * B) →
        0 < τ → 1 < σ →
        ∫ u : ℝ, (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
          fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2)))
          ∂(rhoBulk hρ lam₀ B) ≤
          (cStar + δ) * (Real.pi / τ) + 2200 / (τ ^ 2 * Real.sqrt B) := by
  obtain ⟨hcont_ρ, hnn_ρ, hmeas_eq, _, _, htend_ρ⟩ := lemma4_digamma_density_full hρ
  have hev := htend_ρ.eventually (Iic_mem_nhds (show cStar < cStar + δ by linarith))
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hev
  set B₁ : ℝ := max (max 100 (16 * lam₀ + 16)) (16 * max U₀ 1)
  refine ⟨B₁, le_max_left _ _, fun {B z τ σ} hB hz1 _hz2 hτ _hσ => ?_⟩
  have hB100 : 100 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB_pos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB16_ge_U0 : max U₀ 1 ≤ B / 16 := by
    have : 16 * max U₀ 1 ≤ B := (le_max_right _ _).trans hB
    linarith
  have hlam_le_B16 : lam₀ ≤ B / 16 := by
    have : 16 * lam₀ + 16 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
    linarith
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by linarith)
  have hfejer := integrable_fejerH_and_integral_le hτ
  -- Split `Icc lam₀ B = Ico lam₀ (B / 16) ∪ Icc (B / 16) B` and bound each term!
  let f1 : ℝ → ℝ := fun u => fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2))
  let f2 : ℝ → ℝ := fun u => fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))
  have hf1_cont : Continuous f1 := by
    dsimp only [f1]; unfold rootCoord
    exact (hfejer.1.comp (by fun_prop)).mul (by fun_prop)
  have hf2_cont : Continuous f2 := by
    dsimp only [f2]; unfold rootCoord
    exact (hfejer.1.comp (by fun_prop)).mul (by fun_prop)
  have hf1_le1 : ∀ u : ℝ, 0 ≤ f1 u ∧ f1 u ≤ 1 := fun u =>
    ⟨mul_nonneg (fejerH_nonneg _ _) (Real.exp_pos _).le,
     (mul_le_of_le_one_right (fejerH_nonneg _ _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans (fejerH_le_one _ _)⟩
  have hf2_le1 : ∀ u : ℝ, 0 ≤ f2 u ∧ f2 u ≤ 1 := fun u =>
    ⟨mul_nonneg (fejerH_nonneg _ _) (Real.exp_pos _).le,
     (mul_le_of_le_one_right (fejerH_nonneg _ _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans (fejerH_le_one _ _)⟩
  have hf1_int : Integrable f1 (rhoBulk hρ lam₀ B) :=
    (integrable_const (1 : ℝ)).mono' hf1_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hf1_le1 u).1]; exact (hf1_le1 u).2)
  have hf2_int : Integrable f2 (rhoBulk hρ lam₀ B) :=
    (integrable_const (1 : ℝ)).mono' hf2_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hf2_le1 u).1]; exact (hf2_le1 u).2)
  rw [integral_add hf1_int hf2_int]
  -- Bound `∫ f2 dρ_B ≤ 240 / (τ^2 √B)` since `|-rootCoord u - z| ≥ √B` for all `u ≥ 0`:
  have hM_rho : (rhoBulk hρ lam₀ B univ).toReal ≤ 240 * Real.sqrt B := rhoBulk_univ_le hρ hlam hB1
  have hf2_bd : ∫ u : ℝ, f2 u ∂(rhoBulk hρ lam₀ B) ≤ 240 / (τ ^ 2 * Real.sqrt B) := by
    have hpt : ∀ u : ℝ, f2 u ≤ 1 / (τ ^ 2 * B) := fun u => by
      dsimp only [f2]
      have h1 : f2 u ≤ fejerH τ (-rootCoord u - z) :=
        mul_le_of_le_one_right (fejerH_nonneg _ _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hr0 : 0 ≤ rootCoord u := by unfold rootCoord; positivity
      have hneg : -rootCoord u - z ≤ -Real.sqrt B := by linarith
      have hne : -rootCoord u - z ≠ 0 := by linarith [Real.sqrt_pos.mpr hB_pos]
      have h2 := fejerH_le_inv_sq hτ hne
      have hsq : B ≤ (-rootCoord u - z) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg B) (show Real.sqrt B ≤ rootCoord u + z by linarith) 2
        rw [Real.sq_sqrt hB_pos.le] at this
        calc B ≤ (rootCoord u + z) ^ 2 := this
          _ = (-rootCoord u - z) ^ 2 := by ring
      have h3 : 1 / (τ ^ 2 * (-rootCoord u - z) ^ 2) ≤ 1 / (τ ^ 2 * B) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsq (sq_nonneg τ))
      exact (h1.trans h2).trans h3
    calc ∫ u, f2 u ∂(rhoBulk hρ lam₀ B)
        ≤ ∫ _u, (1 / (τ ^ 2 * B)) ∂(rhoBulk hρ lam₀ B) := integral_mono hf2_int (integrable_const _) hpt
      _ = (rhoBulk hρ lam₀ B univ).toReal * (1 / (τ ^ 2 * B)) := by rw [integral_const, Measure.real_def, smul_eq_mul]
      _ ≤ (240 * Real.sqrt B) * (1 / (τ ^ 2 * B)) := mul_le_mul_of_nonneg_right hM_rho (by positivity)
      _ = 240 / (τ ^ 2 * Real.sqrt B) := by
          have hrt : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
          have hne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          field_simp; rw [hrt]
  -- Split `∫ f1 dρ_B` at `B / 16`:
  have hsplit : ∫ u : ℝ, f1 u ∂(rhoBulk hρ lam₀ B) =
      (∫ u in Ico lam₀ (B / 16), f1 u ∂(digammaMeasure hρ)) +
      (∫ u in Icc (B / 16) B, f1 u ∂(digammaMeasure hρ)) := by
    unfold rhoBulk
    have hunion : Icc lam₀ B = Ico lam₀ (B / 16) ∪ Icc (B / 16) B :=
      (Set.Ico_union_Icc_eq_Icc hlam_le_B16 (by linarith)).symm
    have hdisj : Disjoint (Ico lam₀ (B / 16)) (Icc (B / 16) B) :=
      Set.disjoint_left.mpr fun u h1 h2 => not_lt.mpr h2.1 h1.2
    have hf1_int' : IntegrableOn f1 (Icc lam₀ B) (digammaMeasure hρ) := hf1_int
    rw [hunion] at hf1_int' ⊢
    exact setIntegral_union hdisj measurableSet_Icc
      (hf1_int'.mono_set Set.subset_union_left) (hf1_int'.mono_set Set.subset_union_right)
  -- Bound low part `u ∈ Ico lam₀ (B / 16)`: `rootCoord u ≤ (1/2) √B`, so `|rootCoord u - z| ≥ (1/2) √B`, `f1 u ≤ 4 / (τ^2 B)`:
  have hlow_bd : ∫ u in Ico lam₀ (B / 16), f1 u ∂(digammaMeasure hρ) ≤ 960 / (τ ^ 2 * Real.sqrt B) := by
    have hsub : Ico lam₀ (B / 16) ⊆ Icc lam₀ B := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
    haveI : IsFiniteMeasure ((digammaMeasure hρ).restrict (Ico lam₀ (B / 16))) := by
      constructor; rw [Measure.restrict_apply_univ]
      exact (measure_mono hsub).trans_lt (by have := measure_lt_top (rhoBulk hρ lam₀ B) univ; rwa [rhoBulk, Measure.restrict_apply_univ] at this)
    have hpt : ∀ u ∈ Ico lam₀ (B / 16), f1 u ≤ 4 / (τ ^ 2 * B) := fun u hu => by
      have hr_le : rootCoord u ≤ (1 / 2 : ℝ) * Real.sqrt B := by
        unfold rootCoord
        have h1 : Real.sqrt u ≤ Real.sqrt (B / 16) := Real.sqrt_le_sqrt hu.2.le
        have h2 : Real.sqrt (B / 16) = Real.sqrt B / 4 := by
          rw [Real.sqrt_div hB_pos.le, show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hdist : (1 / 2 : ℝ) * Real.sqrt B ≤ z - rootCoord u := by linarith
      have hne : rootCoord u - z ≠ 0 := by linarith [Real.sqrt_pos.mpr hB_pos]
      have hsq : B / 4 ≤ (rootCoord u - z) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdist 2
        rw [mul_pow, Real.sq_sqrt hB_pos.le] at this
        calc B / 4 = (1 / 2 : ℝ) ^ 2 * B := by ring
          _ ≤ (z - rootCoord u) ^ 2 := this
          _ = (rootCoord u - z) ^ 2 := by ring
      have h1 : f1 u ≤ fejerH τ (rootCoord u - z) :=
        mul_le_of_le_one_right (fejerH_nonneg _ _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have h2 := fejerH_le_inv_sq hτ hne
      have h3 : 1 / (τ ^ 2 * (rootCoord u - z) ^ 2) ≤ 4 / (τ ^ 2 * B) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg τ]
      exact (h1.trans h2).trans h3
    have hf1_on : IntegrableOn f1 (Icc lam₀ B) (digammaMeasure hρ) := hf1_int
    have hlow_fin : (digammaMeasure hρ) (Ico lam₀ (B / 16)) ≠ ⊤ :=
      ((measure_mono hsub).trans_lt (by have h := measure_lt_top (rhoBulk hρ lam₀ B) univ; rwa [rhoBulk, Measure.restrict_apply_univ] at h)).ne
    have hbulk_fin : (digammaMeasure hρ) (Icc lam₀ B) ≠ ⊤ := by
      have h := measure_lt_top (rhoBulk hρ lam₀ B) univ; rw [rhoBulk, Measure.restrict_apply_univ] at h; exact h.ne
    calc ∫ u in Ico lam₀ (B / 16), f1 u ∂(digammaMeasure hρ)
        ≤ ∫ _u in Ico lam₀ (B / 16), (4 / (τ ^ 2 * B)) ∂(digammaMeasure hρ) :=
          setIntegral_mono_on (hf1_on.mono_set hsub) (integrableOn_const (hs := hlow_fin)) measurableSet_Ico hpt
      _ = ((digammaMeasure hρ) (Ico lam₀ (B / 16))).toReal * (4 / (τ ^ 2 * B)) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ (rhoBulk hρ lam₀ B univ).toReal * (4 / (τ ^ 2 * B)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [rhoBulk, Measure.restrict_apply_univ]
          exact ENNReal.toReal_mono hbulk_fin (measure_mono hsub)
      _ ≤ (240 * Real.sqrt B) * (4 / (τ ^ 2 * B)) := mul_le_mul_of_nonneg_right hM_rho (by positivity)
      _ = 960 / (τ ^ 2 * Real.sqrt B) := by
          have hrt : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
          have hne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          calc (240 * Real.sqrt B) * (4 / (τ ^ 2 * B))
              = 960 * Real.sqrt B / (τ ^ 2 * Real.sqrt B ^ 2) := by rw [hrt]; ring
            _ = 960 / (τ ^ 2 * Real.sqrt B) := by field_simp [hne]
  -- Bound high part `u ∈ Icc (B / 16) B` via Lemma 4 density + change of variables `u = r^2 / 4`:
  have hhi_bd : ∫ u in Icc (B / 16) B, f1 u ∂(digammaMeasure hρ) ≤ (cStar + δ) * (Real.pi / τ) := by
    haveI : IsFiniteMeasure (tiltedDigammaZ hρ 1) := tiltedDigammaZ_isFinite hρ zero_le_one
    have hcont_inv := (measure_eq_withDensity_of_integrable_charFun (tiltedDigammaZ hρ 1)
      (integrable_charFun_tiltedDigammaZ hρ le_rfl)).1
    have hmeas_ρ : Measurable (digammaDensity hρ) := by
      unfold digammaDensity
      exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    have hI_sub_pos : Icc (B / 16) B ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le (by positivity) hu.1
    have hint_hi : IntegrableOn (fun u => digammaDensity hρ u * f1 u) (Icc (B / 16) B) volume :=
      ((hcont_ρ.mono hI_sub_pos).mul hf1_cont.continuousOn).integrableOn_Icc
    have hrestrict_wd : (volume.withDensity (fun u => ENNReal.ofReal (digammaDensity hρ u))).restrict (Icc (B / 16) B) =
        (volume.restrict (Icc (B / 16) B)).withDensity (fun u => ENNReal.ofReal (digammaDensity hρ u)) := by
      ext t ht
      rw [Measure.restrict_apply ht, withDensity_apply _ (ht.inter measurableSet_Icc),
        withDensity_apply _ ht, Measure.restrict_restrict ht]
    have hrew : ∫ u in Icc (B / 16) B, f1 u ∂(digammaMeasure hρ) =
        ∫ u in Icc (B / 16) B, digammaDensity hρ u * f1 u ∂volume := by
      rw [hmeas_eq, hrestrict_wd]
      exact integral_withDensity_ofReal_mul hmeas_ρ (Filter.Eventually.of_forall hnn_ρ) hf1_cont.measurable
    rw [hrew]
    -- On `u ∈ [B / 16, B]`, `digammaDensity hρ u ≤ (cStar + δ) / √u` and `f1 u ≤ fejerH τ (2√u - z)`:
    have hpt : ∀ u ∈ Icc (B / 16) B,
        digammaDensity hρ u * f1 u ≤ (cStar + δ) * (fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹) := fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have hu_U0 : U₀ ≤ u := le_trans (le_max_left U₀ 1) (hB16_ge_U0.trans hu.1)
      have hρ_le : Real.sqrt u * digammaDensity hρ u ≤ cStar + δ := hU₀ u hu_U0
      have hρ_div : digammaDensity hρ u ≤ (cStar + δ) * (Real.sqrt u)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hu_pos), mul_comm]; exact hρ_le
      have hf1_le : f1 u ≤ fejerH τ (2 * Real.sqrt u - z) :=
        mul_le_of_le_one_right (fejerH_nonneg _ _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      calc digammaDensity hρ u * f1 u
          ≤ ((cStar + δ) * (Real.sqrt u)⁻¹) * fejerH τ (2 * Real.sqrt u - z) :=
            mul_le_mul hρ_div hf1_le (hf1_le1 u).1 (by unfold cStar; positivity)
        _ = (cStar + δ) * (fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹) := by ring
    have hint_rhs : IntegrableOn (fun u => (cStar + δ) * (fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹))
        (Icc (B / 16) B) volume := by
      have hcont : ContinuousOn (fun u : ℝ => (cStar + δ) * (fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹))
          (Icc (B / 16) B) := by
        refine continuousOn_const.mul ((hfejer.1.comp (by fun_prop)).continuousOn.mul ?_)
        refine ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun u hu => ?_
        exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hu.1)).ne'
      exact hcont.integrableOn_Icc
    have hstep1 : ∫ u in Icc (B / 16) B, digammaDensity hρ u * f1 u ≤
        (cStar + δ) * ∫ u in (B / 16)..B, fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹ := by
      have h1 := setIntegral_mono_on hint_hi hint_rhs measurableSet_Icc hpt
      rw [integral_const_mul] at h1
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact h1
    -- Change of variables `r = 2 √u`, `u = r^2 / 4`, `du = (r / 2) dr = √u dr`!
    -- Specifically, `∫ r in (√B / 2)..(2 √B), fejerH τ (r - z) = ∫ u in (B / 16)..B, fejerH τ (2 √u - z) * (√u)⁻¹`!
    have hcov : ∫ u in (B / 16)..B, fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹ =
        ∫ r in (Real.sqrt B / 2)..(2 * Real.sqrt B), fejerH τ (r - z) := by
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := Real.sqrt B / 2) (b := 2 * Real.sqrt B)
        (f := fun r : ℝ => r ^ 2 / 4) (f' := fun r : ℝ => r / 2)
        (g := fun u : ℝ => fejerH τ (2 * Real.sqrt u - z) * (Real.sqrt u)⁻¹)
        (fun r _ => by
          have h := (hasDerivAt_pow 2 r).div_const (4 : ℝ)
          convert h using 1; ring)
        (by fun_prop)
        (by
          refine ((hfejer.1.comp (by fun_prop)).continuousOn.mul ?_)
          refine ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun u hu => ?_
          rw [Set.mem_image] at hu
          rcases hu with ⟨r, hr, rfl⟩
          rw [uIcc_of_le (by linarith [Real.sqrt_nonneg B] : Real.sqrt B / 2 ≤ 2 * Real.sqrt B)] at hr
          have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
          exact (Real.sqrt_pos.mpr (by positivity)).ne')
      have ha_eq : (Real.sqrt B / 2) ^ 2 / 4 = B / 16 := by rw [div_pow, Real.sq_sqrt hB_pos.le]; ring
      have hb_eq : (2 * Real.sqrt B) ^ 2 / 4 = B := by rw [mul_pow, Real.sq_sqrt hB_pos.le]; ring
      rw [ha_eq, hb_eq] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (by linarith [Real.sqrt_nonneg B] : Real.sqrt B / 2 ≤ 2 * Real.sqrt B)] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have hrt : Real.sqrt (r ^ 2 / 4) = r / 2 := by
        rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le,
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
      dsimp only [Function.comp_apply]
      rw [hrt, mul_div_cancel₀ r two_ne_zero, mul_assoc, inv_mul_cancel₀ (by positivity : r / 2 ≠ 0), mul_one]
    have hfejer_int_le : ∫ r in (Real.sqrt B / 2)..(2 * Real.sqrt B), fejerH τ (r - z) ≤ Real.pi / τ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg B])]
      have hint_shift : Integrable (fun r : ℝ => fejerH τ (r - z)) volume := hfejer.2.1.comp_sub_right z
      calc ∫ r in Ioc (Real.sqrt B / 2) (2 * Real.sqrt B), fejerH τ (r - z)
          ≤ ∫ r : ℝ, fejerH τ (r - z) :=
            setIntegral_le_integral hint_shift (Filter.Eventually.of_forall fun _ => fejerH_nonneg _ _)
        _ = ∫ t : ℝ, fejerH τ t := integral_sub_right_eq_self (fejerH τ) z
        _ ≤ Real.pi / τ := hfejer.2.2
    rw [hcov] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left hfejer_int_le (by unfold cStar; positivity))
  have h1200 : 240 / (τ ^ 2 * Real.sqrt B) + 960 / (τ ^ 2 * Real.sqrt B) ≤ 2200 / (τ ^ 2 * Real.sqrt B) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith [hf2_bd, hlow_bd, hhi_bd, hsplit, h1200]

/-! ## 2. Deconvolution Atom-Mass Upper Bound -/

/-- Rescaled finite input measure `v' = ∑ i, e^{C_A} w'_i δ_{pts'_i + lam₀}`. -/
noncomputable def rescaledFiniteInput (lam₀ A : ℝ) {k' : ℕ} (pts' : Fin k' → ℝ)
    (w' : ProbDist (Fin k')) : Measure ℝ :=
  ∑ i : Fin k', ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)

lemma rescaledFiniteInput_isFiniteMeasure (lam₀ A : ℝ) {k' : ℕ} (pts' : Fin k' → ℝ)
    (w' : ProbDist (Fin k')) : IsFiniteMeasure (rescaledFiniteInput lam₀ A pts' w') := by
  constructor
  unfold rescaledFiniteInput
  have haux : ∀ s : Finset (Fin k'),
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)) univ < ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨by simp, ih⟩
  exact haux Finset.univ

lemma rescaledFiniteInput_Iio_zero {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) {k' : ℕ} (pts' : Fin k' → ℝ)
    (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')) :
    rescaledFiniteInput lam₀ A pts' w' (Iio 0) = 0 := by
  unfold rescaledFiniteInput
  have haux : ∀ s : Finset (Fin k'),
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)) (Iio 0) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hu : 0 ≤ pts' a + lam₀ := add_nonneg (hpts' a).1 hlam
      simp [Measure.dirac_apply' _ measurableSet_Iio, hu]
  exact haux Finset.univ

lemma rescaledFiniteInput_univ (lam₀ A : ℝ) {k' : ℕ} (pts' : Fin k' → ℝ)
    (w' : ProbDist (Fin k')) :
    (rescaledFiniteInput lam₀ A pts' w' univ).toReal = Real.exp (dtpcCapNats lam₀ A A) := by
  unfold rescaledFiniteInput
  have haux : ∀ s : Finset (Fin k'),
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)) univ =
        ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * ∑ i ∈ s, w'.pmf i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, Finset.sum_insert ha,
        Measure.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one, mul_add,
        ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (w'.nonneg a))
          (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => w'.nonneg i))]
  rw [haux Finset.univ, w'.sum_one, mul_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma integral_rescaledFiniteInput_continuous {lam₀ A : ℝ} {k' : ℕ} (pts' : Fin k' → ℝ)
    (w' : ProbDist (Fin k')) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u : ℝ, f u ∂(rescaledFiniteInput lam₀ A pts' w') =
      ∑ i : Fin k', Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i * f (pts' i + lam₀) := by
  unfold rescaledFiniteInput
  have haux : ∀ s : Finset (Fin k'),
      ∫ u : ℝ, f u ∂(∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)) =
        ∑ i ∈ s, Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i * f (pts' i + lam₀) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hint_a : Integrable f (ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf a) • Measure.dirac (pts' a + lam₀)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint_s : Integrable f (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) • Measure.dirac (pts' i + lam₀)) := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb]
          have hb_int : Integrable f (ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * w'.pmf b) • Measure.dirac (pts' b + lam₀)) :=
            (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
          exact hb_int.add_measure iht
      rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, ih, Finset.sum_insert ha,
        integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (w'.nonneg a)),
        smul_eq_mul, integral_dirac' _ _ hf.stronglyMeasurable]
  exact haux Finset.univ

/-- Exact Fubini pairing of `deconvKernel τ σ (x - z)` with `evenGaussConvMeasure 1 μ x`:
    `∫ x, K_{τ,σ}(x - z) * (φ * μ̃)(x) dx = (1/2) ∫ (H_{τ,σ}(r(u) - z) + H_{τ,σ}(-r(u) - z)) dμ(u)`. -/
lemma integral_deconvKernel_mul_evenGaussConvMeasure {τ σ z : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x : ℝ => deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 μ x) volume ∧
    (∫ x : ℝ, deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 μ x) =
      (1 / 2 : ℝ) * ∫ u : ℝ,
        (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
         fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))) ∂μ := by
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  set κ := σ ^ 2 / (σ ^ 2 - 1)
  have hK_cont : Continuous (deconvKernel τ σ) := by
    unfold deconvKernel
    refine ((continuous_const.mul (by fun_prop)).mul ?_)
    have hcont2 : Continuous (fun x : ℝ => ∫ η in Ioc (-2 * τ) (2 * τ),
        fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)) := by
      refine continuous_of_dominated (bound := fun η => fejerHat τ η * Real.exp (2 * κ * τ ^ 2)) ?_ ?_ ?_ ?_
      · intro x; exact (((continuous_fejerHat τ).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · intro x; filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fejerHat_nonneg hτ η),
          abs_of_nonneg (Real.exp_pos _).le]
        have hη2 : η ^ 2 ≤ (2 * τ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg η) (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩) 2
        have hexp : Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) ≤ Real.exp (2 * κ * τ ^ 2) :=
          Real.exp_le_exp.mpr (by dsimp [κ]; nlinarith [show 0 < σ ^ 2 / (σ ^ 2 - 1) by positivity])
        calc fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * |Real.cos _|
            ≤ fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (fejerHat_nonneg hτ η) (Real.exp_pos _).le)
          _ ≤ fejerHat τ η * Real.exp (2 * κ * τ ^ 2) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (fejerHat_nonneg hτ η)
      · exact ((continuous_fejerHat τ).mul continuous_const).integrableOn_Ioc
      · filter_upwards with η; fun_prop
    exact hcont2.congr fun x => (intervalIntegral.integral_of_le (by linarith)).symm
  have hK_int : Integrable (fun x : ℝ => |deconvKernel τ σ (x - z)|) volume := by
    have hdom : Integrable (fun x : ℝ => (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2) *
        Real.exp (-(1 / (2 * (σ ^ 2 - 1))) * (x - z) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (show 0 < 1 / (2 * (σ ^ 2 - 1)) by positivity)).comp_sub_right z).const_mul _
    refine hdom.mono' (hK_cont.comp (continuous_id.sub continuous_const)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_deconvKernel_le hτ hσ (x - z)
    refine h1.trans_eq ?_
    symm; rw [mul_assoc (σ / Real.sqrt (σ ^ 2 - 1)), ← Real.exp_add]; congr 2; dsimp only [κ]; ring
  have hprod_int : Integrable (fun p : ℝ × ℝ => deconvKernel τ σ (p.1 - z) *
      (gaussPdf (p.1 - rootCoord p.2) + gaussPdf (p.1 + rootCoord p.2))) (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => deconvKernel τ σ (p.1 - z) *
        (gaussPdf (p.1 - rootCoord p.2) + gaussPdf (p.1 + rootCoord p.2))) (volume.prod μ) := by
      unfold gaussPdf rootCoord
      exact ((hK_cont.comp (continuous_fst.sub continuous_const)).mul (by fun_prop)).aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ × ℝ => 2 * |deconvKernel τ σ (p.1 - z)|) (volume.prod μ) :=
      (hK_int.const_mul 2).comp_fst (μ := volume) (ν := μ)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    have hg1 : ∀ t : ℝ, gaussPdf t ≤ 1 := fun t => by
      unfold gaussPdf
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      have h2 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
      nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (add_nonneg (show 0 ≤ gaussPdf (p.1 - rootCoord p.2) by unfold gaussPdf; positivity)
        (show 0 ≤ gaussPdf (p.1 + rootCoord p.2) by unfold gaussPdf; positivity))]
    nlinarith [abs_nonneg (deconvKernel τ σ (p.1 - z)), hg1 (p.1 - rootCoord p.2), hg1 (p.1 + rootCoord p.2)]
  have hpt_x : ∀ x : ℝ, deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 μ x =
      (1 / 2 : ℝ) * ∫ u : ℝ, deconvKernel τ σ (x - z) * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) ∂μ := fun x => by
    unfold evenGaussConvMeasure; simp only [one_mul]
    rw [← mul_assoc, mul_comm (deconvKernel τ σ (x - z)) (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
  have hint_x : Integrable (fun x : ℝ => deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 μ x) volume := by
    simp_rw [hpt_x]; exact hprod_int.integral_prod_left.const_mul (1 / 2 : ℝ)
  refine ⟨hint_x, ?_⟩
  simp_rw [hpt_x]
  rw [integral_const_mul, integral_integral_swap hprod_int]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  -- Evaluate `∫ x, K_{τ,σ}(x - z) * (φ(x - r) + φ(x + r)) dx` by shifting `y = x - z`:
  set r := rootCoord u
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => deconvKernel τ σ (x - z) * (gaussPdf (x - r) + gaussPdf (x + r))) z
  rw [← hshift]
  have hpt_y : ∀ y : ℝ, deconvKernel τ σ (y + z - z) * (gaussPdf (y + z - r) + gaussPdf (y + z + r)) =
      deconvKernel τ σ y * gaussPdf ((r - z) - y) + deconvKernel τ σ y * gaussPdf ((-r - z) - y) := fun y => by
    rw [add_sub_cancel_right, mul_add]
    have h1 : gaussPdf (y + z - r) = gaussPdf ((r - z) - y) := by unfold gaussPdf; congr 2; ring
    have h2 : gaussPdf (y + z + r) = gaussPdf ((-r - z) - y) := by unfold gaussPdf; congr 2; ring
    rw [h1, h2]
  simp_rw [hpt_y]
  have hi : ∀ t : ℝ, Integrable (fun y : ℝ => deconvKernel τ σ y * gaussPdf (t - y)) volume := fun t => by
    have hK0 : Integrable (fun y : ℝ => |deconvKernel τ σ y|) volume := by
      have h := hK_int.comp_add_right z; simpa using h
    refine hK0.mono' ((hK_cont.mul (by unfold gaussPdf; fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ gaussPdf (t - y) by unfold gaussPdf; positivity)]
    have hg1 : gaussPdf (t - y) ≤ 1 := by
      unfold gaussPdf
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      have h2 : Real.exp (-((t - y) ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (t - y)])
      nlinarith [Real.exp_pos (-((t - y) ^ 2) / 2)]
    exact mul_le_of_le_one_right (abs_nonneg _) hg1
  rw [integral_add (hi (r - z)) (hi (-r - z)),
    integral_deconvKernel_mul_gaussPdf hτ hσ (r - z),
    integral_deconvKernel_mul_gaussPdf hτ hσ (-r - z)]

/-- **Deconvolution Atom-Mass Upper Bound:**
    For any finite feasible input `(k', pts', w')`, any point `u_0 ≥ 0` with `z = rootCoord u_0`,
    and any `τ > 0`, `σ > 1`, `W ≥ 0`, letting `G(x) = (φ * (ρ̃_B - ṽ'))(x)`, if
    `∀ x, |G x| ≤ M_G` and `√(∫_{Icc (z - W) (z + W)} G(x)^2) ≤ E_loc`, then
    `∑_{i : pts' i + lam₀ = u_0} e^{C_A} w'_i`
    `≤ ∫ (H_{τ,σ}(r - z) + H_{τ,σ}(-r - z)) dρ_B + 2 √(∫ K_{τ,σ}^2) E_loc + 2 (∫_{|t| ≥ W} |K_{τ,σ}|) M_G`. -/
theorem deconv_atom_mass_bound (hρ : DigammaInfDivInput) {lam₀ A τ σ W u₀ M_G E_loc : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hτ : 0 < τ) (hσ : 1 < σ) (hW : 0 ≤ W)
    (hMG : 0 ≤ M_G) (hEloc : 0 ≤ E_loc)
    {k' : ℕ} (pts' : Fin k' → ℝ) (w' : ProbDist (Fin k'))
    (hG_sup : ∀ x : ℝ, |evenGaussConvMeasure 1 (rhoBulk hρ lam₀ (A + lam₀)) x -
        evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x| ≤ M_G)
    (hG_loc : Real.sqrt (∫ x in Icc (rootCoord u₀ - W) (rootCoord u₀ + W),
        (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ (A + lam₀)) x -
         evenGaussConvMeasure 1 (rescaledFiniteInput lam₀ A pts' w') x) ^ 2) ≤ E_loc) :
    let B := A + lam₀
    let z := rootCoord u₀
    (∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
        Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i) ≤
      (∫ u : ℝ, (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
          fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2)))
        ∂(rhoBulk hρ lam₀ B)) +
      2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) * E_loc +
      2 * (∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t|) * M_G := by
  intro B z
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure (rescaledFiniteInput lam₀ A pts' w') := rescaledFiniteInput_isFiniteMeasure lam₀ A pts' w'
  let v' := rescaledFiniteInput lam₀ A pts' w'
  let G : ℝ → ℝ := fun x => evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 v' x
  -- Step 1: Fubini identity for `∫ K_{τ,σ}(x - z) * G(x) dx`:
  have h1 := integral_deconvKernel_mul_evenGaussConvMeasure hτ hσ (z := z) (rhoBulk hρ lam₀ B)
  have h2 := integral_deconvKernel_mul_evenGaussConvMeasure hτ hσ (z := z) v'
  have hpair : ∫ x : ℝ, deconvKernel τ σ (x - z) * G x =
      (1 / 2 : ℝ) * (∫ u : ℝ, (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
          fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))) ∂(rhoBulk hρ lam₀ B)) -
      (1 / 2 : ℝ) * (∫ u : ℝ, (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
          fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))) ∂v') := by
    have hsub : ∀ x : ℝ, deconvKernel τ σ (x - z) * G x =
        deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
        deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 v' x := fun x => mul_sub _ _ _
    simp_rw [hsub]; rw [integral_sub h1.1 h2.1, h1.2, h2.2]
  -- Step 2: Lower bound on the `v'` integral: `∑_{u'_i = u₀} e^{C_A} w'_i ≤ ∫ (H(r-z) + H(-r-z)) dv'`:
  have hfejer := integrable_fejerH_and_integral_le hτ
  have hH_cont : Continuous (fun u : ℝ =>
      fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
      fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))) := by
    unfold rootCoord; exact ((hfejer.1.comp (by fun_prop)).mul (by fun_prop)).add ((hfejer.1.comp (by fun_prop)).mul (by fun_prop))
  have hv'_lb : ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
        Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i ≤
      ∫ u : ℝ, (fejerH τ (rootCoord u - z) * Real.exp (-((rootCoord u - z) ^ 2) / (2 * σ ^ 2)) +
          fejerH τ (-rootCoord u - z) * Real.exp (-((-rootCoord u - z) ^ 2) / (2 * σ ^ 2))) ∂v' := by
    rw [integral_rescaledFiniteInput_continuous pts' w' hH_cont]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
            Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
            Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i *
              (fejerH τ (rootCoord (pts' i + lam₀) - z) * Real.exp (-((rootCoord (pts' i + lam₀) - z) ^ 2) / (2 * σ ^ 2)) +
               fejerH τ (-rootCoord (pts' i + lam₀) - z) * Real.exp (-((-rootCoord (pts' i + lam₀) - z) ^ 2) / (2 * σ ^ 2))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have heq : pts' i + lam₀ = u₀ := (Finset.mem_filter.mp hi).2
          rw [heq]
          have h0 : fejerH τ (rootCoord u₀ - z) * Real.exp (-((rootCoord u₀ - z) ^ 2) / (2 * σ ^ 2)) = 1 := by
            dsimp only [z]; simp [fejerH]
          have hnn2 : 0 ≤ fejerH τ (-rootCoord u₀ - z) * Real.exp (-((-rootCoord u₀ - z) ^ 2) / (2 * σ ^ 2)) :=
            mul_nonneg (fejerH_nonneg _ _) (Real.exp_pos _).le
          rw [h0]
          exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (w'.nonneg i)) (by linarith)
      _ ≤ ∑ i : Fin k', Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i * _ :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (w'.nonneg i))
              (add_nonneg (mul_nonneg (fejerH_nonneg _ _) (Real.exp_pos _).le)
                (mul_nonneg (fejerH_nonneg _ _) (Real.exp_pos _).le))
  -- Step 3: Split `|∫ K_{τ,σ}(x - z) * G(x) dx|` at `J := Icc (z - W) (z + W)`:
  set J : Set ℝ := Icc (z - W) (z + W)
  have hK_sq_int := (l2_deconvKernel_le hτ hσ).1
  have hG_int_J : IntegrableOn (fun x => G x ^ 2) J volume :=
    (((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)).pow 2).continuousOn.integrableOn_Icc
  have hKG_int : Integrable (fun x : ℝ => deconvKernel τ σ (x - z) * G x) volume := by
    have hsub : (fun x : ℝ => deconvKernel τ σ (x - z) * G x) =
        fun x => deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
                 deconvKernel τ σ (x - z) * evenGaussConvMeasure 1 v' x := by ext x; exact mul_sub _ _ _
    rw [hsub]; exact h1.1.sub h2.1
  have hsplit_KG : ∫ x : ℝ, deconvKernel τ σ (x - z) * G x =
      (∫ x in J, deconvKernel τ σ (x - z) * G x) + ∫ x in Jᶜ, deconvKernel τ σ (x - z) * G x :=
    (integral_add_compl measurableSet_Icc hKG_int).symm
  -- Local Cauchy–Schwarz on `J`:
  have hloc_bd : |∫ x in J, deconvKernel τ σ (x - z) * G x| ≤
      Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) * E_loc := by
    have hK_J : IntegrableOn (fun x => (deconvKernel τ σ (x - z)) ^ 2) J volume :=
      (hK_sq_int.comp_sub_right z).integrableOn
    set a := Real.sqrt (∫ x in J, (deconvKernel τ σ (x - z)) ^ 2)
    set b := Real.sqrt (∫ x in J, G x ^ 2)
    have ha_le : a ≤ Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc ∫ x in J, (deconvKernel τ σ (x - z)) ^ 2
          ≤ ∫ x : ℝ, (deconvKernel τ σ (x - z)) ^ 2 :=
            setIntegral_le_integral (hK_sq_int.comp_sub_right z) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = ∫ t : ℝ, (deconvKernel τ σ t) ^ 2 := integral_sub_right_eq_self (fun t => (deconvKernel τ σ t) ^ 2) z
    have hcs : |∫ x in J, deconvKernel τ σ (x - z) * G x| ≤ a * b := by
      have ha_sq : a ^ 2 = ∫ x in J, (deconvKernel τ σ (x - z)) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hb_sq : b ^ 2 = ∫ x in J, G x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      by_cases ha0 : a = 0
      · have h0 : ∫ x in J, (deconvKernel τ σ (x - z)) ^ 2 = 0 := by rw [← ha_sq, ha0, zero_pow two_ne_zero]
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hK_J).mp h0
        have hae0 : ∀ᵐ x ∂(volume.restrict J), deconvKernel τ σ (x - z) * G x = 0 :=
          hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, zero_mul]
        rw [integral_eq_zero_of_ae hae0, abs_zero, ha0, zero_mul]
      · by_cases hb0 : b = 0
        · have h0 : ∫ x in J, G x ^ 2 = 0 := by rw [← hb_sq, hb0, zero_pow two_ne_zero]
          have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hG_int_J).mp h0
          have hae0 : ∀ᵐ x ∂(volume.restrict J), deconvKernel τ σ (x - z) * G x = 0 :=
            hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, mul_zero]
          rw [integral_eq_zero_of_ae hae0, abs_zero, hb0, mul_zero]
        · have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
          rw [abs_le]
          constructor
          · have hnn : 0 ≤ ∫ x in J, (b * deconvKernel τ σ (x - z) + a * G x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
            have hexp : ∀ x, (b * deconvKernel τ σ (x - z) + a * G x) ^ 2 =
                b ^ 2 * (deconvKernel τ σ (x - z)) ^ 2 + 2 * a * b * (deconvKernel τ σ (x - z) * G x) + a ^ 2 * G x ^ 2 := fun _ => by ring
            simp_rw [hexp] at hnn
            have h12 : IntegrableOn (fun x => b ^ 2 * (deconvKernel τ σ (x - z)) ^ 2 +
                2 * a * b * (deconvKernel τ σ (x - z) * G x)) J volume :=
              (hK_J.const_mul _).add (hKG_int.integrableOn.const_mul _)
            rw [integral_add h12 (hG_int_J.const_mul _),
              integral_add (hK_J.const_mul _) (hKG_int.integrableOn.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, ← ha_sq, ← hb_sq] at hnn
            nlinarith [mul_pos ha_pos hb_pos]
          · have hnn : 0 ≤ ∫ x in J, (b * deconvKernel τ σ (x - z) - a * G x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
            have hexp : ∀ x, (b * deconvKernel τ σ (x - z) - a * G x) ^ 2 =
                b ^ 2 * (deconvKernel τ σ (x - z)) ^ 2 - 2 * a * b * (deconvKernel τ σ (x - z) * G x) + a ^ 2 * G x ^ 2 := fun _ => by ring
            simp_rw [hexp] at hnn
            have h12 : IntegrableOn (fun x => b ^ 2 * (deconvKernel τ σ (x - z)) ^ 2 -
                2 * a * b * (deconvKernel τ σ (x - z) * G x)) J volume :=
              (hK_J.const_mul _).sub (hKG_int.integrableOn.const_mul _)
            rw [integral_add h12 (hG_int_J.const_mul _),
              integral_sub (hK_J.const_mul _) (hKG_int.integrableOn.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, ← ha_sq, ← hb_sq] at hnn
            nlinarith [mul_pos ha_pos hb_pos]
    exact hcs.trans (mul_le_mul ha_le hG_loc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Tail `L¹` bound on `Jᶜ`:
  have htail_bd : |∫ x in Jᶜ, deconvKernel τ σ (x - z) * G x| ≤
      (∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t|) * M_G := by
    have hK_int_abs : Integrable (fun x : ℝ => |deconvKernel τ σ (x - z)|) volume := by
      have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
      set κ := σ ^ 2 / (σ ^ 2 - 1)
      have hdom : Integrable (fun x : ℝ => (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2) *
          Real.exp (-(1 / (2 * (σ ^ 2 - 1))) * (x - z) ^ 2)) volume :=
        ((integrable_exp_neg_mul_sq (show 0 < 1 / (2 * (σ ^ 2 - 1)) by positivity)).comp_sub_right z).const_mul _
      have hmeas : AEStronglyMeasurable (fun x : ℝ => |deconvKernel τ σ (x - z)|) volume := by
        have h := Real.continuous_sqrt.comp_aestronglyMeasurable (hK_sq_int.comp_sub_right z).aestronglyMeasurable
        exact h.congr (Filter.Eventually.of_forall fun x => Real.sqrt_sq_eq_abs _)
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_deconvKernel_le hτ hσ (x - z)).trans_eq ?_
      symm; rw [mul_assoc (σ / Real.sqrt (σ ^ 2 - 1)), ← Real.exp_add]; congr 2; dsimp only [κ]; ring
    calc |∫ x in Jᶜ, deconvKernel τ σ (x - z) * G x|
        ≤ ∫ x in Jᶜ, |deconvKernel τ σ (x - z) * G x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Jᶜ, |deconvKernel τ σ (x - z)| * M_G := by
          refine integral_mono hKG_int.integrableOn.abs (hK_int_abs.integrableOn.mul_const M_G) fun x => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG_sup x) (abs_nonneg _)
      _ = (∫ x in Jᶜ, |deconvKernel τ σ (x - z)|) * M_G := integral_mul_const _ _
      _ ≤ (∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t|) * M_G := by
          gcongr
          have hsub : Jᶜ ⊆ (fun x => x - z) ⁻¹' {t : ℝ | W ≤ |t|} := fun x hx => by
            simp only [J, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
            simp only [Set.mem_preimage, Set.mem_setOf_eq]
            rcases hx with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          calc ∫ x in Jᶜ, |deconvKernel τ σ (x - z)|
              ≤ ∫ x in (fun x => x - z) ⁻¹' {t : ℝ | W ≤ |t|}, |deconvKernel τ σ (x - z)| :=
                setIntegral_mono_set hK_int_abs.integrableOn (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
            _ = ∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t| := by
                have this := MeasureTheory.integral_sub_right_eq_self (μ := volume)
                  (fun t : ℝ => ({t : ℝ | W ≤ |t|}).indicator (fun s => |deconvKernel τ σ s|) t) z
                have hmeas_t : MeasurableSet {t : ℝ | W ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
                have hind : (fun x : ℝ => ({t : ℝ | W ≤ |t|}).indicator (fun s => |deconvKernel τ σ s|) (x - z)) =
                    ((fun x => x - z) ⁻¹' {t : ℝ | W ≤ |t|}).indicator (fun x => |deconvKernel τ σ (x - z)|) := by
                  ext x; by_cases hx : W ≤ |x - z| <;> simp [Set.indicator, hx]
                calc ∫ x in (fun x => x - z) ⁻¹' {t : ℝ | W ≤ |t|}, |deconvKernel τ σ (x - z)|
                    = ∫ x : ℝ, ((fun x => x - z) ⁻¹' {t : ℝ | W ≤ |t|}).indicator (fun x => |deconvKernel τ σ (x - z)|) x :=
                      (integral_indicator (hmeas_t.preimage (measurable_id.sub_const z))).symm
                  _ = ∫ x : ℝ, ({t : ℝ | W ≤ |t|}).indicator (fun s => |deconvKernel τ σ s|) (x - z) := rfl
                  _ = ∫ t : ℝ, ({t : ℝ | W ≤ |t|}).indicator (fun s => |deconvKernel τ σ s|) t := this
                  _ = ∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t| := integral_indicator hmeas_t
  have hKG_abs : |∫ x : ℝ, deconvKernel τ σ (x - z) * G x| ≤
      Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) * E_loc +
      (∫ t in {t : ℝ | W ≤ |t|}, |deconvKernel τ σ t|) * M_G := by
    rw [hsplit_KG]
    exact (abs_add_le _ _).trans (add_le_add hloc_bd htail_bd)
  have hKG_ge := (abs_le.mp hKG_abs).1
  linarith

/-! ## 3. Subinterval Mass Lower Bound (for Theorem 3 Riemann Sum) -/

set_option maxHeartbeats 800000 in
/-- **Subinterval Mass Lower Bound (generalization of `middle_half_mass_lower_bound`):**
    For any `1/4 ≤ a < b ≤ 3/4` and `δ > 0`, there exist `B₀ ≥ 1000` and `ε₀ > 0` such that
    for all `A ≥ 1` with `B = A + lam₀ ≥ B₀`, `0 ≤ ε ≤ ε₀`, `opt : ShamaiOptimizer lam₀ A`,
    and any feasible `(k', pts', w')` with capacity gap `≤ ε`:
    `((2 * √b - 2 * √a) * cStar - δ) * √B ≤ ∑_{u'_i ∈ [a B, b B]} e^{C_A} w'_i`. -/
theorem subinterval_mass_lower_bound (hρ : DigammaInfDivInput) {lam₀ a b δ : ℝ}
    (hlam : 0 ≤ lam₀) (ha : (1 / 4 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 3 / 4)
    (hLM : LapidothMoserInput lam₀) (hδ : 0 < δ) :
    ∃ (B₀ ε₀ : ℝ), 1000 ≤ B₀ ∧ 0 < ε₀ ∧
      ∀ {A ε : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (hε0 : 0 ≤ ε) (hε : ε ≤ ε₀)
        (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
        (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')),
        dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε →
        ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ) * Real.sqrt (A + lam₀) ≤
          ∑ i ∈ Finset.univ.filter (fun i => a * (A + lam₀) ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * (A + lam₀)),
            Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := by
  obtain ⟨B₁, C₁, C₂, C₃, hB₁, _, _, hC₃, hbulk⟩ := lemma2_part3_full hρ hlam
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (tendsto_sqrt_mul_digammaWeight.eventually (Ici_mem_nhds (by linarith : cStar - δ / 8 < cStar)))
  have hcStar_pos : 0 < cStar := by unfold cStar; positivity
  obtain ⟨A_LM, hA_LM⟩ := eventually_atTop.mp
    (hLM.exp_cap_div_sqrt_tendsto.eventually (Iic_mem_nhds (by linarith : 2 * cStar < 3 * cStar)))
  set ε₀ : ℝ := (δ / (24 * cStar)) ^ 2
  set B₀ : ℝ := max (max B₁ (max (A_LM + lam₀ + 1) (10 * (Y₀ : ℝ) + 10000)))
    (max (max ((8 * C₃ * cStar / δ + 1) ^ 12) ((4 / (b - a) + 1) ^ 4))
      (max ((48 * cStar / δ + 1) ^ 4) ((64 * cStar / δ + 1) ^ 4)))
  refine ⟨B₀, ε₀, le_trans hB₁ ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro A ε hA hB hε0 hε opt k' pts' hpts' w' hgap
  set B : ℝ := A + lam₀
  have hB1000 : 1000 ≤ B := le_trans (le_trans hB₁ ((le_max_left _ _).trans (le_max_left _ _))) hB
  have hB_pos : 0 < B := by linarith
  have hB_B1 : B₁ ≤ B := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hB
  have hA_ge_LM : A_LM ≤ A := by
    have h1 : A_LM + lam₀ + 1 ≤ B := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hB
    dsimp [B] at h1; linarith
  have hLM_bd : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt B := by
    have h := hA_LM A hA_ge_LM
    rwa [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)] at h
  -- Inner count range `I_in = Icc yLo yHi` with `yLo = ⌈a B + B^{3/4}⌉`, `yHi = ⌊b B - B^{3/4}⌋`:
  have hB34_small : 4 * B ^ (3 / 4 : ℝ) ≤ (b - a) * B := by
    have h1 : 4 / (b - a) ≤ B ^ (1 / 4 : ℝ) := by
      have hge : (4 / (b - a) + 1) ^ 4 ≤ B :=
        le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hB
      have hpow := Real.rpow_le_rpow (by positivity) hge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow; linarith
    have hB1 : B = B ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hB_pos]; norm_num
    rw [div_le_iff₀ (by linarith)] at h1
    calc 4 * B ^ (3 / 4 : ℝ)
        ≤ (B ^ (1 / 4 : ℝ) * (b - a)) * B ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB_pos.le _)
      _ = (b - a) * (B ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by ring
      _ = (b - a) * B := by rw [← hB1]
  set yLo : ℕ := Nat.ceil (a * B + B ^ (3 / 4 : ℝ))
  set yHi : ℕ := Nat.floor (b * B - B ^ (3 / 4 : ℝ))
  have hyLo_le_yHi : yLo ≤ yHi := by
    have h1 : (yLo : ℝ) ≤ a * B + B ^ (3 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : b * B - B ^ (3 / 4 : ℝ) - 1 < (yHi : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (1 : ℝ) ≤ B ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hcast : (yLo : ℝ) ≤ (yHi : ℝ) := by linarith
    exact_mod_cast hcast
  have hyLo_ge_Y0 : max 1 Y₀ ≤ yLo := by
    have h1 : 10 * (Y₀ : ℝ) + 10000 ≤ B := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hB
    have h2 : a * B + B ^ (3 / 4 : ℝ) ≤ (yLo : ℝ) := Nat.le_ceil _
    have hcast : ((max 1 Y₀ : ℕ) : ℝ) ≤ (yLo : ℝ) := by
      push_cast; apply max_le <;> nlinarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
    exact_mod_cast hcast
  set I_in := Finset.Icc yLo yHi
  -- Step 1: Lower bound `∑_{y ∈ I_in} digammaWeight y ≥ ((2√b - 2√a) cStar - δ/2) √B`:
  have hq_sum_lb : ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2) * Real.sqrt B ≤
      ∑ y ∈ I_in, digammaWeight y := by
    have hterm : ∀ y ∈ I_in, (cStar - δ / 8) * (Real.sqrt (y : ℝ))⁻¹ ≤ digammaWeight y := fun y hy => by
      have hy_Y0 : Y₀ ≤ y := le_trans (le_max_right 1 Y₀) (hyLo_ge_Y0.trans (Finset.mem_Icc.mp hy).1)
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < max 1 Y₀) (hyLo_ge_Y0.trans (Finset.mem_Icc.mp hy).1))
      have h1 := hY₀ y hy_Y0
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hy_pos), mul_comm]; exact h1
    have hsum1 : (cStar - δ / 8) * ∑ y ∈ I_in, (Real.sqrt (y : ℝ))⁻¹ ≤ ∑ y ∈ I_in, digammaWeight y := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hsum_inv := sum_inv_sqrt_ge (le_trans (le_max_left 1 Y₀) hyLo_ge_Y0) hyLo_le_yHi
    -- `√(yHi + 1) - √yLo ≥ (√b - √a) √B - 4 B^(1/4)`:
    have hsqrt_diff : (Real.sqrt b - Real.sqrt a) * Real.sqrt B - 4 * B ^ (1 / 4 : ℝ) ≤
        Real.sqrt ((yHi + 1 : ℕ) : ℝ) - Real.sqrt (yLo : ℝ) := by
      have hhi : Real.sqrt b * Real.sqrt B - 2 * B ^ (1 / 4 : ℝ) ≤ Real.sqrt ((yHi + 1 : ℕ) : ℝ) := by
        have h1 : b * B - B ^ (3 / 4 : ℝ) ≤ ((yHi + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have h2 : (Real.sqrt b * Real.sqrt B - 2 * B ^ (1 / 4 : ℝ)) ^ 2 ≤ b * B - B ^ (3 / 4 : ℝ) := by
          have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
          have hB34 : Real.sqrt B * B ^ (1 / 4 : ℝ) = B ^ (3 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
          have hrtb : (1 / 2 : ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
          have h4_le : (4 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
            have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4 ^ (4 : ℕ)) (by linarith : (4 : ℝ) ^ (4 : ℕ) ≤ B) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
          have h4rt : 4 * Real.sqrt B ≤ B ^ (3 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_left h4_le (Real.sqrt_nonneg B)
            linarith [hB34]
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hB_pos.le, hB12]
          have hcross : 2 * (Real.sqrt b * Real.sqrt B) * (2 * B ^ (1 / 4 : ℝ)) = 4 * Real.sqrt b * B ^ (3 / 4 : ℝ) := by
            rw [← hB34]; ring
          nlinarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ), hcross, hrtb, h4rt]
        have h3 := Real.le_sqrt_of_sq_le (h2.trans h1)
        exact h3
      have hlo : Real.sqrt (yLo : ℝ) ≤ Real.sqrt a * Real.sqrt B + 2 * B ^ (1 / 4 : ℝ) := by
        have h1 : (yLo : ℝ) ≤ a * B + 2 * B ^ (3 / 4 : ℝ) := by
          have ha1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * B + B ^ (3 / 4 : ℝ))).le
          have h34 : (1 : ℝ) ≤ B ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          linarith
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
        have hB34 : Real.sqrt B * B ^ (1 / 4 : ℝ) = B ^ (3 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
        have hrta : (1 / 2 : ℝ) ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hB_pos.le, hB12]
        have hcross : 2 * (Real.sqrt a * Real.sqrt B) * (2 * B ^ (1 / 4 : ℝ)) = 4 * Real.sqrt a * B ^ (3 / 4 : ℝ) := by
          rw [← hB34]; ring
        nlinarith [Real.sqrt_nonneg B, Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
      linarith
    have hB14_small : 8 * cStar * B ^ (1 / 4 : ℝ) ≤ (δ / 8) * Real.sqrt B := by
      have hge : (64 * cStar / δ + 1) ^ 4 ≤ B :=
        le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hB
      have hpow := Real.rpow_le_rpow (by positivity) hge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow
      have hdiv : 64 * cStar / δ ≤ B ^ (1 / 4 : ℝ) := by linarith
      rw [div_le_iff₀ hδ] at hdiv
      have hrt : Real.sqrt B = B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
      rw [hrt]; nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
    have hdiff_le2 : 2 * Real.sqrt b - 2 * Real.sqrt a ≤ 2 := by
      have h1 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h2 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
      linarith
    by_cases hc : cStar - δ / 8 ≤ 0
    · have hlhs : ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2) * Real.sqrt B ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.sqrt_nonneg B)
      exact hlhs.trans (Finset.sum_nonneg fun y _ => (digammaWeight_pos y).le)
    · push_neg at hc
      have hmul := mul_le_mul_of_nonneg_left (hsqrt_diff.trans (by linarith : _ ≤ (1 / 2 : ℝ) * ∑ y ∈ I_in, (Real.sqrt (y : ℝ))⁻¹)) hc.le
      have hprod1 : (cStar - δ / 8) * ((Real.sqrt b - Real.sqrt a) * Real.sqrt B) ≥
          ((Real.sqrt b - Real.sqrt a) * cStar - δ / 8) * Real.sqrt B := by
        have : (Real.sqrt b - Real.sqrt a) * (δ / 8) ≤ δ / 8 := by nlinarith [hdiff_le2]
        nlinarith [Real.sqrt_nonneg B]
      have hprod2 : (cStar - δ / 8) * (4 * B ^ (1 / 4 : ℝ)) ≤ (δ / 16) * Real.sqrt B := by
        nlinarith [hB14_small, Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
      have hsum2 : 2 * ((cStar - δ / 8) * ((Real.sqrt b - Real.sqrt a) * Real.sqrt B - 4 * B ^ (1 / 4 : ℝ))) ≤
          ∑ y ∈ I_in, digammaWeight y := by linarith only [hsum1, hmul]
      rw [mul_sub] at hsum2
      have h1 : 2 * (((Real.sqrt b - Real.sqrt a) * cStar - δ / 8) * Real.sqrt B - (δ / 16) * Real.sqrt B) ≤
          ∑ y ∈ I_in, digammaWeight y := by linarith only [hsum2, hprod1, hprod2]
      have h2 : ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2) * Real.sqrt B ≤
          2 * (((Real.sqrt b - Real.sqrt a) * cStar - δ / 8) * Real.sqrt B - (δ / 16) * Real.sqrt B) := by
        nlinarith only [hδ, Real.sqrt_nonneg B]
      exact h2.trans h1
  -- Step 2: Compare `∑_{I_in} q_A` with `∑_{I_in} q` via `lemma2_part3_full`, `∑_{I_in} q'` via `l1_output_diff_le_two_sqrt_eps`,
  -- and `∑_{I_in} q'` with `v'([a B, b B])` via `poisson_chebyshev_sum_le`:
  have hbulk' := hbulk hA hB_B1 opt
  have hqA_ge_q : (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * (∑ y ∈ I_in, digammaWeight y) ≤ ∑ y ∈ I_in, opt.rescaledQ y := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
    have hy1 : (1 / 100 : ℝ) * B ≤ (y : ℝ) := by
      have := (Nat.le_ceil (a * B + B ^ (3 / 4 : ℝ))).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
      nlinarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
    have hy2 : (y : ℝ) ≤ (94 / 100 : ℝ) * B := by
      have := (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by nlinarith [hB34_small]))
      nlinarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
    have hg := (hbulk'.2.2 y hy1 hy2).1
    have hq_pos : 0 < digammaWeight y := digammaWeight_pos y
    have hrat : 1 - C₃ * B ^ (-(1 / 12 : ℝ)) ≤ opt.rescaledQ y / digammaWeight y := by
      linarith [(abs_le.mp hg).1]
    exact (le_div_iff₀ hq_pos).mp hrat
  have hl1 := l1_output_diff_le_two_sqrt_eps hlam (by linarith) hε0 opt pts' hpts' w' hgap
  have hq'_ge_qA : ∑ y ∈ I_in, opt.rescaledQ y - Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε) ≤
      ∑ y ∈ I_in, Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y := by
    have hdiff : ∑ y ∈ I_in, (opt.optQ y - outputPmf lam₀ pts' w' y) ≤ 2 * Real.sqrt ε :=
      (Finset.sum_le_sum fun y _ => by
        linarith [le_abs_self (opt.optQ y - outputPmf lam₀ pts' w' y), abs_sub_comm (opt.optQ y) (outputPmf lam₀ pts' w' y)]).trans
        ((hl1.1.sum_le_tsum I_in fun _ _ => abs_nonneg _).trans hl1.2)
    have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (dtpcCapNats lam₀ A A)).le
    rw [Finset.mul_sum] at hmul
    simp_rw [mul_sub] at hmul
    rw [Finset.sum_sub_distrib] at hmul
    unfold ShamaiOptimizer.rescaledQ; linarith
  -- Chebyshev: `∑_{y ∈ I_in} Q'(y) ≤ P'([a B, b B]) + B^{-1/2}`!
  have hcheb_global : ∑ y ∈ I_in, outputPmf lam₀ pts' w' y ≤
      (∑ i ∈ Finset.univ.filter (fun i => a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B), w'.pmf i) +
      B ^ (-(1 / 2 : ℝ)) := by
    unfold outputPmf; rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B),
          ∑ y ∈ I_in, w'.pmf i * poissonPmf (pts' i + lam₀) y ≤
        ∑ i ∈ Finset.univ.filter (fun i => a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B), w'.pmf i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      have hle1 : ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y ≤ 1 := by
        have hs := poissonPmf_hasSum_one (add_nonneg (hpts' i).1 hlam)
        exact (hs.summable.sum_le_tsum I_in fun _ _ => poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) _).trans hs.tsum_eq.le
      exact mul_le_of_le_one_right (w'.nonneg i) hle1
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B)),
          ∑ y ∈ I_in, w'.pmf i * poissonPmf (pts' i + lam₀) y ≤ B ^ (-(1 / 2 : ℝ)) := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ (a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B)),
              w'.pmf i * B ^ (-(1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (w'.nonneg i)
            have hnot := (Finset.mem_filter.mp hi).2
            have hfar : ∀ y ∈ I_in, B ^ (3 / 4 : ℝ) ≤ |(y : ℝ) - (pts' i + lam₀)| := fun y hy => by
              have hy_lo : a * B + B ^ (3 / 4 : ℝ) ≤ (y : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
              have hy_hi : (y : ℝ) ≤ b * B - B ^ (3 / 4 : ℝ) :=
                (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by nlinarith [hB34_small]))
              rw [not_and_or, not_le, not_le] at hnot
              rcases hnot with hlt | hgt
              · rw [abs_of_pos (by linarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)])]; linarith
              · rw [abs_of_neg (by linarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)])]; linarith
            have hc := poisson_chebyshev_sum_le (add_nonneg (hpts' i).1 hlam) (Real.rpow_pos_of_pos hB_pos _) I_in hfar
            have hu_le : pts' i + lam₀ ≤ B := by dsimp [B]; linarith [(hpts' i).2]
            calc ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y ≤ (pts' i + lam₀) / (B ^ (3 / 4 : ℝ)) ^ 2 := hc
              _ ≤ B / (B ^ (3 / 4 : ℝ)) ^ 2 := div_le_div_of_nonneg_right hu_le (by positivity)
              _ = B ^ (1 : ℝ) / B ^ (3 / 2 : ℝ) := by
                  rw [Real.rpow_one, ← Real.rpow_natCast (B ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hB_pos.le]; norm_num
              _ = B ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub hB_pos]; norm_num
        _ = (∑ i ∈ Finset.univ.filter (fun i => ¬ (a * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ b * B)), w'.pmf i) * B ^ (-(1 / 2 : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * B ^ (-(1 / 2 : ℝ)) := by
            gcongr; rw [← w'.sum_one]; exact Finset.sum_le_univ_sum_of_nonneg w'.nonneg
        _ = B ^ (-(1 / 2 : ℝ)) := one_mul _
    linarith
  -- Combine all margins cleanly:
  have hC3_small : C₃ * B ^ (-(1 / 12 : ℝ)) * cStar ≤ δ / 8 := by
    have hge : (8 * C₃ * cStar / δ + 1) ^ 12 ≤ B :=
      le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hB
    have hpow := Real.rpow_le_rpow (by positivity) hge (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow
    have h1 : 8 * C₃ * cStar / δ ≤ B ^ (1 / 12 : ℝ) := by linarith
    rw [div_le_iff₀ hδ] at h1
    rw [Real.rpow_neg hB_pos.le]
    have h2 : C₃ * (B ^ (1 / 12 : ℝ))⁻¹ * cStar ≤ δ / 8 ↔ C₃ * cStar ≤ (δ / 8) * B ^ (1 / 12 : ℝ) := by
      have hpos : 0 < B ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hB_pos _
      rw [mul_comm C₃, mul_assoc, inv_mul_le_iff₀ hpos]; constructor <;> intro h <;> linarith
    exact h2.mpr (by linarith)
  have hε_small : Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε) ≤ (δ / 4) * Real.sqrt B := by
    have hrt_ε : Real.sqrt ε ≤ δ / (24 * cStar) := by
      have := Real.sqrt_le_sqrt hε; rwa [Real.sqrt_sq (by positivity)] at this
    calc Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε)
        ≤ (3 * cStar * Real.sqrt B) * (2 * (δ / (24 * cStar))) :=
          mul_le_mul hLM_bd (mul_le_mul_of_nonneg_left hrt_ε (by norm_num)) (by positivity) (by positivity)
      _ = (δ / 4) * Real.sqrt B := by field_simp [hcStar_pos.ne']; ring
  have hcheb_small : Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ)) ≤ (δ / 8) * Real.sqrt B := by
    have hge : (48 * cStar / δ + 1) ^ 4 ≤ B :=
      le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hB
    have hpow := Real.rpow_le_rpow (by positivity) hge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow
    have h1 : 24 * cStar / δ ≤ Real.sqrt B := by
      have h2 : B ^ (1 / 4 : ℝ) ≤ Real.sqrt B := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : 24 * cStar / δ ≤ 48 * cStar / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
      linarith
    have h2 : Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ)) ≤ 3 * cStar := by
      have hinv : Real.sqrt B * B ^ (-(1 / 2 : ℝ)) = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; simp
      calc Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ))
          ≤ (3 * cStar * Real.sqrt B) * B ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hLM_bd (by positivity)
        _ = 3 * cStar := by rw [mul_assoc, hinv, mul_one]
    rw [div_le_iff₀ hδ] at h1; linarith
  by_cases htriv : (2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2 ≤ 0
  · have hlhs : ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ) * Real.sqrt B ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg B)
    exact hlhs.trans (Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (w'.nonneg i))
  · push_neg at htriv
    have hdiff_le1 : 2 * Real.sqrt b - 2 * Real.sqrt a ≤ 1 := by
      have h1 : Real.sqrt b ≤ Real.sqrt (3 / 4 : ℝ) := Real.sqrt_le_sqrt hb
      have h2 : (1 / 2 : ℝ) ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have h3 : Real.sqrt (3 / 4 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      linarith
    have h1m_nn : 0 ≤ 1 - C₃ * B ^ (-(1 / 12 : ℝ)) := by
      have h3 : δ / 2 < cStar := by nlinarith
      have hC3_le : C₃ * B ^ (-(1 / 12 : ℝ)) ≤ 1 / 4 := le_of_mul_le_mul_right (by linarith) hcStar_pos
      linarith
    have hcheb_mul := mul_le_mul_of_nonneg_left hcheb_global (Real.exp_pos (dtpcCapNats lam₀ A A)).le
    rw [Finset.mul_sum, mul_add, Finset.mul_sum] at hcheb_mul
    have hqA_lb := (mul_le_mul_of_nonneg_left hq_sum_lb h1m_nn).trans hqA_ge_q
    have hprod_ge : ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2 - δ / 8) * Real.sqrt B ≤
        (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * (((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2) * Real.sqrt B) := by
      have h1 : C₃ * B ^ (-(1 / 12 : ℝ)) * ((2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2) ≤ δ / 8 := by
        have ha1 : (2 * Real.sqrt b - 2 * Real.sqrt a) * cStar - δ / 2 ≤ cStar := by nlinarith
        have hb1 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hC₃.le (Real.rpow_nonneg hB_pos.le (-(1 / 12 : ℝ))))
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg B)
      linarith
    linarith [Real.sqrt_nonneg B]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
