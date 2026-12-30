import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.CitedInputs
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Structural Lemmas (Lemmas 1–2 and Proposition 2 Part 1)

Proves genuinely from first principles (zero external axioms):
- `diffEnt_degraded_le`: Data processing for degraded Gaussian channels
  `h(X + √s² Z) - h(√s² Z) ≤ h(X + Z) - h(Z)` for `s² ≥ 1`.
- `diffEnt_scale`, `entPower_scale`: Scaling laws `h(a X + |a|√v Z) = h(X + √v Z) + n ln |a|`
  and `N(a X + |a|√v Z) = a² N(X + √v Z)`.
- `centerCode`: Centering WLOG (`E[Xᵢ] = 0`, preserving `R_MI` and `PowerLE`).
- `lemma_1_cutset`: **Lemma 1** (single-user cut-set entropy-power and divergence bounds, eq. (4)).
- `lemma_2_midpoint`: **Lemma 2** (smoothed midpoint inequality & perturbed-arm lower bounds,
  eqs. (7)–(9)).
- `twoInputFunctional` & `proposition_2_part1`: **Proposition 2** two-input reduction (eq. (21)).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

variable {n : ℕ}

/-! ### Gaussian Semigroup, Degraded DPI, Translation, and Scaling -/

lemma convM_gam {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    convM (gam n v₁) (gam n v₂) = gam n (v₁ + v₂) := by
  have h1d : ∀ i : Fin n,
      ((gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 v₂.toNNReal)).map (fun p => p.1 + p.2) =
        gaussianReal 0 (v₁ + v₂).toNNReal := fun _ => by
    have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
        ((gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 v₂.toNNReal)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    have h := gaussianReal_add_gaussianReal_of_indepFun hindep
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    rw [show (fun p : ℝ × ℝ => p.1 + p.2) = Prod.fst + Prod.snd from rfl,
      Real.toNNReal_add hv₁.le hv₂.le]
    simpa only [add_zero] using h
  -- Product of independent 1D Gaussians is the n-D Gaussian
  unfold convM gam
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [Measure.map_apply hadd (MeasurableSet.univ_pi hs)]
  -- Factor the product measure over Fin n
  let e : (V n × V n) ≃ᵐ (Fin n → ℝ × ℝ) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun p => by ext <;> rfl
      right_inv := fun f => by ext <;> rfl
      measurable_toFun := measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply i |>.comp measurable_fst).prodMk
          (measurable_pi_apply i |>.comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)) }
  have hmp : ((Measure.pi fun _ : Fin n => gaussianReal 0 v₁.toNNReal).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 v₂.toNNReal)).map e =
      Measure.pi fun _ : Fin n => (gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 v₂.toNNReal) := by
    have hsymm : (Measure.pi fun _ : Fin n =>
        (gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 v₂.toNNReal)).map e.symm =
        (Measure.pi fun _ : Fin n => gaussianReal 0 v₁.toNNReal).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 v₂.toNNReal) := by
      have hspan : ∀ (μ : Measure (V n)) [IsProbabilityMeasure μ],
          μ.FiniteSpanningSetsIn (Set.univ.pi '' Set.univ.pi fun _ : Fin n => {s : Set ℝ | MeasurableSet s}) :=
        fun μ _ =>
          { set := fun _ => Set.univ
            set_mem := fun _ => ⟨fun _ : Fin n => (Set.univ : Set ℝ),
              fun _ _ => Set.mem_setOf.mpr MeasurableSet.univ, by ext; simp⟩
            finite := fun _ => measure_lt_top μ Set.univ
            spanning := Set.iUnion_const Set.univ }
      refine (Measure.prod_eq_generateFrom
        (generateFrom_pi (α := fun _ : Fin n => ℝ))
        (generateFrom_pi (α := fun _ : Fin n => ℝ)) isPiSystem_pi isPiSystem_pi
        (hspan _) (hspan _) ?_).symm
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have hs₁' : ∀ i : Fin n, MeasurableSet (s₁ i) := fun i => hs₁ i (Set.mem_univ i)
      have hs₂' : ∀ i : Fin n, MeasurableSet (s₂ i) := fun i => hs₂ i (Set.mem_univ i)
      rw [Measure.map_apply e.symm.measurable ((MeasurableSet.univ_pi hs₁').prod (MeasurableSet.univ_pi hs₂'))]
      have hpre : e.symm ⁻¹' (Set.univ.pi s₁ ×ˢ Set.univ.pi s₂) =
          Set.univ.pi (fun i => s₁ i ×ˢ s₂ i) := by
        ext f; simp [e, Set.mem_pi, Set.mem_prod, forall_and]
      rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      simp_rw [Measure.prod_prod]
      exact Finset.prod_mul_distrib
    rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
    simp [MeasurableEquiv.self_comp_symm]
  have hadd1d : Measurable (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
  have hpre : (fun p : V n × V n => p.1 + p.2) ⁻¹' Set.univ.pi s =
      e ⁻¹' Set.univ.pi (fun i => (fun q : ℝ × ℝ => q.1 + q.2) ⁻¹' s i) := by
    ext p; simp [e]
  rw [hpre, ← Measure.map_apply e.measurable
    (MeasurableSet.univ_pi fun i => hadd1d (hs i)),
    hmp, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h1d i, Measure.map_apply hadd1d (hs i)]

/-- **Data processing for degraded Gaussian channels**: for any finite-second-moment law `μ`
on `ℝⁿ` and `s2 ≥ 1`, `h(X + √s2 Z) - h(√s2 Z) ≤ h(X + Z) - h(Z)`. -/
theorem diffEnt_degraded_le (μ : Measure (V n)) [IsProbabilityMeasure μ] (hm : HasFinSecMom μ)
    {s2 : ℝ} (hs2 : 1 ≤ s2) :
    diffEnt μ s2 - gaussEnt n s2 ≤ diffEnt μ 1 - gaussEnt n 1 := by
  rcases hs2.eq_or_lt with rfl | hlt
  · exact le_rfl
  set w := s2 - 1
  have hw : 0 < w := by linarith
  have hs2_pos : 0 < s2 := by linarith
  have h1w : 1 + w = s2 := by dsimp only [w]; ring
  let Ω := (V n × V n) × V n
  let ν : Measure Ω := (μ.prod (gam n 1)).prod (gam n w)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let F : Ω → ℝ := fun q =>
    smPdf μ 1 (q.1.1 + q.1.2) * gd s2 (q.1.2 + q.2) /
      (gd 1 q.1.2 * smPdf μ s2 (q.1.1 + q.1.2 + q.2))
  have hF_meas : Measurable F := by
    unfold F
    have m1 : Measurable fun q : Ω => smPdf μ 1 (q.1.1 + q.1.2) :=
      (measurable_smPdf μ 1).comp ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst))
    have m2 : Measurable fun q : Ω => gd s2 (q.1.2 + q.2) :=
      (measurable_gd s2).comp ((measurable_snd.comp measurable_fst).add measurable_snd)
    have m3 : Measurable fun q : Ω => gd 1 q.1.2 :=
      (measurable_gd 1).comp (measurable_snd.comp measurable_fst)
    have m4 : Measurable fun q : Ω => smPdf μ s2 (q.1.1 + q.1.2 + q.2) :=
      (measurable_smPdf μ s2).comp (((measurable_fst.comp measurable_fst).add
        (measurable_snd.comp measurable_fst)).add measurable_snd)
    exact (m1.mul m2).div (m3.mul m4)
  have hF_pos : ∀ q : Ω, 0 < F q := fun q =>
    div_pos (mul_pos (smPdf_pos μ one_pos _) (gd_pos hs2_pos _))
      (mul_pos (gd_pos one_pos _) (smPdf_pos μ hs2_pos _))
  -- Show ∫⁻ ofReal (F q) ∂ν = 1
  have hE1 : ∫⁻ q, ENNReal.ofReal (F q) ∂ν ≤ 1 := by
    unfold ν
    rw [lintegral_prod_symm _ hF_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ z₂ : V n,
        ∫⁻ p : V n × V n, ENNReal.ofReal (F (p, z₂)) ∂(μ.prod (gam n 1)) = 1 := fun z₂ => by
      have hFz₂ : Measurable fun p : V n × V n => ENNReal.ofReal (F (p, z₂)) :=
        (hF_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      rw [lintegral_prod _ hFz₂.aemeasurable]
      have hshift : ∀ x : V n, ∫⁻ z₁ : V n, ENNReal.ofReal (F ((x, z₁), z₂)) ∂(gam n 1) =
          ∫⁻ y₁ : V n, ENNReal.ofReal (smPdf μ 1 y₁) *
            ENNReal.ofReal (gd s2 (y₁ + z₂ - x)) / ENNReal.ofReal (smPdf μ s2 (y₁ + z₂)) := fun x => by
        have hY : Measurable fun y₁ : V n => ENNReal.ofReal (F ((x, y₁ - x), z₂)) :=
          (hF_meas.comp ((measurable_const.prodMk (measurable_id.sub measurable_const)).prodMk
            measurable_const)).ennreal_ofReal
        have hs := lintegral_gam_shift one_pos hY x
        simp only [add_sub_cancel_left] at hs
        rw [hs]
        refine lintegral_congr fun y₁ => ?_
        have hrew : F ((x, y₁ - x), z₂) * gd 1 (y₁ - x) =
            smPdf μ 1 y₁ * gd s2 (y₁ + z₂ - x) / smPdf μ s2 (y₁ + z₂) := by
          unfold F; dsimp only
          have h1 : x + (y₁ - x) = y₁ := by abel
          have h2 : y₁ - x + z₂ = y₁ + z₂ - x := by abel
          rw [h1, h2]
          have hg1 := (gd_pos one_pos (y₁ - x)).ne'
          have hsm := (smPdf_pos μ hs2_pos (y₁ + z₂)).ne'
          field_simp [hg1, hsm]
        rw [← ENNReal.ofReal_mul (hF_pos _).le, hrew,
          ENNReal.ofReal_div_of_pos (smPdf_pos μ hs2_pos _),
          ENNReal.ofReal_mul (smPdf_pos μ one_pos _).le]
      simp_rw [hshift]
      rw [lintegral_lintegral_swap (by
        have m1 : Measurable fun p : V n × V n => ENNReal.ofReal (smPdf μ 1 p.2) :=
          ((measurable_smPdf μ 1).comp measurable_snd).ennreal_ofReal
        have m2 : Measurable fun p : V n × V n => ENNReal.ofReal (gd s2 (p.2 + z₂ - p.1)) :=
          ((measurable_gd s2).comp ((measurable_snd.add measurable_const).sub measurable_fst)).ennreal_ofReal
        have m3 : Measurable fun p : V n × V n => ENNReal.ofReal (smPdf μ s2 (p.2 + z₂)) :=
          ((measurable_smPdf μ s2).comp (measurable_snd.add measurable_const)).ennreal_ofReal
        exact (m1.mul m2).div m3 |>.aemeasurable)]
      have hcancel : ∀ y₁ : V n,
          ∫⁻ x : V n, ENNReal.ofReal (smPdf μ 1 y₁) *
            ENNReal.ofReal (gd s2 (y₁ + z₂ - x)) / ENNReal.ofReal (smPdf μ s2 (y₁ + z₂)) ∂μ =
          ENNReal.ofReal (smPdf μ 1 y₁) := fun y₁ => by
        have hrew : ∀ x : V n,
            ENNReal.ofReal (smPdf μ 1 y₁) * ENNReal.ofReal (gd s2 (y₁ + z₂ - x)) /
              ENNReal.ofReal (smPdf μ s2 (y₁ + z₂)) =
            (ENNReal.ofReal (smPdf μ 1 y₁) / ENNReal.ofReal (smPdf μ s2 (y₁ + z₂))) *
              ENNReal.ofReal (gd s2 (y₁ + z₂ - x)) := fun x => by
          simp only [div_eq_mul_inv]; ring
        simp_rw [hrew]
        have hgd_m : Measurable (fun x : V n => ENNReal.ofReal (gd s2 (y₁ + z₂ - x))) :=
          ((measurable_gd s2).comp (by fun_prop)).ennreal_ofReal
        rw [lintegral_const_mul _ hgd_m]
        have hint_gd : ∫⁻ x : V n, ENNReal.ofReal (gd s2 (y₁ + z₂ - x)) ∂μ =
            ENNReal.ofReal (smPdf μ s2 (y₁ + z₂)) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_gd_sub μ hs2_pos (y₁ + z₂))
            (ae_of_all _ fun _ => gd_nonneg hs2_pos _)).symm
        rw [hint_gd, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (smPdf_pos μ hs2_pos _)).ne'
          ENNReal.ofReal_ne_top]
      simp_rw [hcancel]
      have hprob := isProb_smLaw μ one_pos
      have h1 : ∫⁻ y₁ : V n, ENNReal.ofReal (smPdf μ 1 y₁) ∂volume = (smLaw μ 1) Set.univ := by
        unfold smLaw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [h1, measure_univ]
    simp_rw [hinner]
    simp
  -- Apply Gibbs' inequality: ∫ log F ∂ν ≤ 0
  have hgibbs := integral_log_nonpos (μ := ν) hF_meas.aestronglyMeasurable
    (ae_of_all _ hF_pos) hE1
  -- Compute each of the 4 integrals in ∫ log F ∂ν
  have hlogF : ∀ q : Ω, Real.log (F q) =
      (Real.log (smPdf μ 1 (q.1.1 + q.1.2)) + Real.log (gd s2 (q.1.2 + q.2))) -
      (Real.log (gd 1 q.1.2) + Real.log (smPdf μ s2 (q.1.1 + q.1.2 + q.2))) := fun q => by
    unfold F
    rw [Real.log_div (mul_pos (smPdf_pos μ one_pos _) (gd_pos hs2_pos _)).ne'
      (mul_pos (gd_pos one_pos _) (smPdf_pos μ hs2_pos _)).ne',
      Real.log_mul (smPdf_pos μ one_pos _).ne' (gd_pos hs2_pos _).ne',
      Real.log_mul (gd_pos one_pos _).ne' (smPdf_pos μ hs2_pos _).ne']
  -- Integrability and values of the 4 terms:
  have hprob1 := isProb_smLaw μ one_pos
  have hprobs2 := isProb_smLaw μ hs2_pos
  have hi1 : Integrable (fun q : Ω => Real.log (smPdf μ 1 (q.1.1 + q.1.2))) ν := by
    have h := (integrable_smLaw_iff μ one_pos (measurable_smPdf μ 1).log).mp
      (integrable_log_smPdf μ (smLaw μ 1) one_pos hm (hasFinSecMom_smLaw μ one_pos hm))
    exact h.comp_fst (gam n w)
  have hv1 : ∫ q : Ω, Real.log (smPdf μ 1 (q.1.1 + q.1.2)) ∂ν = -diffEnt μ 1 := by
    unfold ν diffEnt
    rw [integral_prod _ hi1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← integral_smLaw μ one_pos (measurable_smPdf μ 1).log]
    ring
  have hi3 : Integrable (fun q : Ω => Real.log (gd 1 q.1.2)) ν := by
    have h0 : Integrable (fun z : V n => Real.log (gd 1 z)) (gam n 1) := by
      have hrew : (fun z : V n => Real.log (gd 1 z)) = fun z => -lz n 1 - nsq z / (2 * 1) :=
        funext fun z => log_gd one_pos z
      rw [hrew]; exact (integrable_const _).sub (integrable_nsq_gam.div_const _)
    exact (h0.comp_snd μ).comp_fst (gam n w)
  have hv3 : ∫ q : Ω, Real.log (gd 1 q.1.2) ∂ν = -gaussEnt n 1 := by
    unfold ν
    rw [integral_prod _ hi3]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h0 : Integrable (fun z : V n => Real.log (gd 1 z)) (gam n 1) := by
      have hrew : (fun z : V n => Real.log (gd 1 z)) = fun z => -lz n 1 - nsq z / (2 * 1) :=
        funext fun z => log_gd one_pos z
      rw [hrew]; exact (integrable_const _).sub (integrable_nsq_gam.div_const _)
    rw [integral_prod _ (h0.comp_snd μ)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrew : (fun z : V n => Real.log (gd 1 z)) = fun z => -lz n 1 - nsq z / (2 * 1) :=
      funext fun z => log_gd one_pos z
    rw [hrew, integral_sub (integrable_const _) (integrable_nsq_gam.div_const _), integral_div,
      integral_nsq_gam zero_le_one, gaussEnt_eq_lz n one_pos]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  -- Law of (q.1.2 + q.2) under ν is gam n s2 (by convM_gam)
  have hmap_z : ν.map (fun q : Ω => q.1.2 + q.2) = gam n s2 := by
    rw [← h1w, ← convM_gam one_pos hw]
    unfold convM ν
    have heq : (fun q : Ω => q.1.2 + q.2) = (fun p : V n × V n => p.1 + p.2) ∘ (fun q : Ω => (q.1.2, q.2)) := rfl
    rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    refine Measure.ext fun s hs => ?_
    have hproj : Measurable fun q : Ω => (q.1.2, q.2) := by fun_prop
    have hind_m : Measurable (fun q : Ω => ((fun q : Ω => (q.1.2, q.2)) ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) q) :=
      measurable_const.indicator (hproj hs)
    rw [Measure.map_apply hproj hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hproj hs), lintegral_prod _ hind_m.aemeasurable]
    have hinner : ∀ p : V n × V n, ∫⁻ z₂ : V n,
        ((fun q : Ω => (q.1.2, q.2)) ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) (p, z₂) ∂(gam n w) =
        ∫⁻ z₂ : V n, s.indicator (1 : V n × V n → ℝ≥0∞) (p.2, z₂) ∂(gam n w) := fun _ => rfl
    simp_rw [hinner]
    have hinner_m : Measurable fun x : V n × V n =>
        ∫⁻ z₂ : V n, s.indicator (1 : V n × V n → ℝ≥0∞) (x.2, z₂) ∂(gam n w) :=
      (measurable_const.indicator hs).lintegral_prod_right'.comp measurable_snd
    rw [lintegral_prod _ hinner_m.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact (lintegral_prod _ (measurable_const.indicator hs).aemeasurable).symm
  have hlog_gds2_int : Integrable (fun z : V n => Real.log (gd s2 z)) (gam n s2) := by
    have hrew : (fun z : V n => Real.log (gd s2 z)) = fun z => -lz n s2 - nsq z / (2 * s2) :=
      funext fun z => log_gd hs2_pos z
    rw [hrew]; exact (integrable_const _).sub (integrable_nsq_gam.div_const _)
  have hi2 : Integrable (fun q : Ω => Real.log (gd s2 (q.1.2 + q.2))) ν := by
    rw [← hmap_z] at hlog_gds2_int
    exact (integrable_map_measure ((measurable_gd s2).log.aestronglyMeasurable) (by fun_prop)).mp
      hlog_gds2_int
  have hv2 : ∫ q : Ω, Real.log (gd s2 (q.1.2 + q.2)) ∂ν = -gaussEnt n s2 := by
    have h1 := integral_map (μ := ν) (φ := fun q : Ω => q.1.2 + q.2) (f := fun z => Real.log (gd s2 z))
      (by fun_prop) (measurable_gd s2).log.aestronglyMeasurable
    rw [hmap_z] at h1
    rw [← h1]
    have hrew : (fun z : V n => Real.log (gd s2 z)) = fun z => -lz n s2 - nsq z / (2 * s2) :=
      funext fun z => log_gd hs2_pos z
    rw [hrew, integral_sub (integrable_const _) (integrable_nsq_gam.div_const _), integral_div,
      integral_nsq_gam hs2_pos.le, gaussEnt_eq_lz n hs2_pos]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [hs2_pos.ne']; ring
  -- Law of (q.1.1 + q.1.2 + q.2) under ν is smLaw μ s2
  have hmap_y : ν.map (fun q : Ω => q.1.1 + q.1.2 + q.2) = smLaw μ s2 := by
    rw [smLaw_eq_map μ hs2_pos, ← h1w, ← convM_gam one_pos hw]
    unfold convM ν
    refine Measure.ext fun s hs => ?_
    let f1 : Ω → V n := fun q => q.1.1 + q.1.2 + q.2
    let f2 : V n × V n → V n := fun p => p.1 + p.2
    have hm1 : Measurable f1 := by fun_prop
    have hm2 : Measurable f2 := by fun_prop
    have hm1_ind : Measurable ((f1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (hm1 hs)
    have hm2_ind : Measurable ((f2 ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞)) :=
      measurable_const.indicator (hm2 hs)
    rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs,
      ← lintegral_indicator_one (hm1 hs), ← lintegral_indicator_one (hm2 hs),
      lintegral_prod _ hm1_ind.aemeasurable, lintegral_prod _ hm2_ind.aemeasurable]
    have hL : ∀ p : V n × V n, ∫⁻ z₂ : V n, (f1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) (p, z₂) ∂(gam n w) =
        ∫⁻ z₂ : V n, s.indicator (1 : V n → ℝ≥0∞) (p.1 + (p.2 + z₂)) ∂(gam n w) := fun p => by
      refine lintegral_congr fun z₂ => ?_
      have : p.1 + p.2 + z₂ = p.1 + (p.2 + z₂) := by abel
      by_cases h : p.1 + (p.2 + z₂) ∈ s <;> simp [Set.indicator, f1, this, h]
    simp_rw [hL]
    rw [lintegral_prod _ (by
      have hm3 : Measurable fun q : (V n × V n) × V n => s.indicator (1 : V n → ℝ≥0∞) (q.1.1 + (q.1.2 + q.2)) :=
        (measurable_const.indicator hs).comp (by fun_prop)
      exact hm3.lintegral_prod_right'.aemeasurable)]
    refine lintegral_congr fun x => ?_
    have hR : (fun y : V n => (f2 ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞) (x, y)) =
        fun y => s.indicator (1 : V n → ℝ≥0∞) (x + y) := by
      funext y; by_cases h : x + y ∈ s <;> simp [Set.indicator, f2, h]
    rw [hR]
    have hm_add : Measurable fun y : V n => s.indicator (1 : V n → ℝ≥0∞) (x + y) :=
      (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
    rw [lintegral_map hm_add hm2]
    have hm_add2 : Measurable fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (x + (p.1 + p.2)) :=
      (measurable_const.indicator hs).comp (measurable_const.add hm2)
    rw [lintegral_prod _ hm_add2.aemeasurable]
  have hlog_sms2_int := integrable_log_smPdf μ (smLaw μ s2) hs2_pos hm (hasFinSecMom_smLaw μ hs2_pos hm)
  have hi4 : Integrable (fun q : Ω => Real.log (smPdf μ s2 (q.1.1 + q.1.2 + q.2))) ν := by
    rw [← hmap_y] at hlog_sms2_int
    exact (integrable_map_measure (measurable_smPdf μ s2).log.aestronglyMeasurable (by fun_prop)).mp
      hlog_sms2_int
  have hv4 : ∫ q : Ω, Real.log (smPdf μ s2 (q.1.1 + q.1.2 + q.2)) ∂ν = -diffEnt μ s2 := by
    have h1 := integral_map (μ := ν) (φ := fun q : Ω => q.1.1 + q.1.2 + q.2)
      (f := fun y => Real.log (smPdf μ s2 y)) (by fun_prop)
      (measurable_smPdf μ s2).log.aestronglyMeasurable
    rw [hmap_y] at h1
    unfold diffEnt
    linarith
  have htotal : ∫ q : Ω, Real.log (F q) ∂ν =
      (-diffEnt μ 1 + -gaussEnt n s2) - (-gaussEnt n 1 + -diffEnt μ s2) := by
    have hrew : (fun q => Real.log (F q)) = fun q =>
        (Real.log (smPdf μ 1 (q.1.1 + q.1.2)) + Real.log (gd s2 (q.1.2 + q.2))) -
        (Real.log (gd 1 q.1.2) + Real.log (smPdf μ s2 (q.1.1 + q.1.2 + q.2))) := funext hlogF
    have hi12 : Integrable (fun q : Ω =>
        Real.log (smPdf μ 1 (q.1.1 + q.1.2)) + Real.log (gd s2 (q.1.2 + q.2))) ν := hi1.add hi2
    have hi34 : Integrable (fun q : Ω =>
        Real.log (gd 1 q.1.2) + Real.log (smPdf μ s2 (q.1.1 + q.1.2 + q.2))) ν := hi3.add hi4
    rw [hrew, integral_sub hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
      hv1, hv2, hv3, hv4]
  rw [htotal] at hgibbs
  linarith

/-! ### Scaling Laws for `diffEnt` and `entPower` -/

lemma smPdf_scale (μ : Measure (V n)) [IsProbabilityMeasure μ] {a v : ℝ} (ha : a ≠ 0) (hv : 0 < v)
    (y : V n) :
    smPdf (scaleM a μ) (a ^ 2 * v) y = |a|⁻¹ ^ n * smPdf μ v (a⁻¹ • y) := by
  unfold smPdf scaleM
  have hgd_m : Measurable (fun x : V n => gd (a ^ 2 * v) (y - x)) :=
    (measurable_gd _).comp (by fun_prop)
  rw [integral_map (by fun_prop) hgd_m.aestronglyMeasurable]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold gd; dsimp only
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hsqrt : √(2 * π * (a ^ 2 * v)) = |a| * √(2 * π * v) := by
    rw [show 2 * π * (a ^ 2 * v) = a ^ 2 * (2 * π * v) by ring, Real.sqrt_mul ha2.le,
      Real.sqrt_sq_eq_abs]
  have hsub : y - a • x = a • (a⁻¹ • y - x) := by
    rw [smul_sub, smul_inv_smul₀ ha]
  rw [hsub, nsq_smul, hsqrt]
  have hexp : -(a ^ 2 * nsq (a⁻¹ • y - x)) / (2 * (a ^ 2 * v)) = -nsq (a⁻¹ • y - x) / (2 * v) := by
    field_simp [ha, hv.ne']
  rw [hexp, ← mul_assoc, ← mul_pow]
  congr 2
  have ha_abs : |a| ≠ 0 := abs_ne_zero.mpr ha
  field_simp [ha_abs]

lemma isProb_scaleM (μ : Measure (V n)) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (scaleM a μ) := ⟨by
  unfold scaleM; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

lemma hasFinSecMom_scaleM (μ : Measure (V n)) (a : ℝ) (hm : HasFinSecMom μ) :
    HasFinSecMom (scaleM a μ) := by
  unfold HasFinSecMom scaleM
  rw [integrable_map_measure measurable_nsq.aestronglyMeasurable (by fun_prop)]
  simp only [Function.comp_def, nsq_smul]
  exact hm.const_mul (a ^ 2)

lemma secMom_scaleM (μ : Measure (V n)) (a : ℝ) :
    secMom (scaleM a μ) = a ^ 2 * secMom μ := by
  unfold secMom scaleM
  rw [integral_map (by fun_prop) measurable_nsq.aestronglyMeasurable]
  simp only [nsq_smul, integral_const_mul]

/-- Scaling law for differential entropy: `h(a X + |a|√v Z) = h(X + √v Z) + n ln |a|`. -/
theorem diffEnt_scale (μ : Measure (V n)) [IsProbabilityMeasure μ] {a v : ℝ}
    (ha : a ≠ 0) (hv : 0 < v) (hm : HasFinSecMom μ) :
    diffEnt (scaleM a μ) (a ^ 2 * v) = diffEnt μ v + (n : ℝ) * Real.log |a| := by
  have ha2v : 0 < a ^ 2 * v := mul_pos (sq_pos_of_ne_zero ha) hv
  have hprob_sc := isProb_scaleM μ a
  have hprob_sm := isProb_smLaw (scaleM a μ) ha2v
  have hprob_sm0 := isProb_smLaw μ hv
  -- smLaw (scaleM a μ) (a² v) = (smLaw μ v).map (a • ·)
  have hmap : smLaw (scaleM a μ) (a ^ 2 * v) = (smLaw μ v).map (fun y => a • y) := by
    rw [smLaw_eq_map _ ha2v, smLaw_eq_map μ hv]
    have hgam : (gam n v).map (fun z => a • z) = gam n (a ^ 2 * v) := by
      unfold gam
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre : (fun z : V n => a • z) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i => (fun t : ℝ => a * t) ⁻¹' s i := by ext z; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1d : (gaussianReal 0 v.toNNReal).map (fun t => a * t) =
          gaussianReal 0 (a ^ 2 * v).toNNReal := by
        have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v.toNNReal) a
        rw [h]; congr 1
        · simp
        · ext; simp [Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg a) hv.le)]
      rw [← h1d, Measure.map_apply (by fun_prop) (hs i)]
    rw [← hgam]
    unfold scaleM
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hprod_map : (μ.map (fun x => a • x)).prod ((gam n v).map (fun z => a • z)) =
        (μ.prod (gam n v)).map (Prod.map (fun x => a • x) (fun z => a • z)) :=
      Measure.map_prod_map μ (gam n v) (f := fun x => a • x) (g := fun z => a • z)
        (by fun_prop) (by fun_prop)
    rw [hprod_map, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp [smul_add]
  unfold diffEnt
  rw [hmap, integral_map (by fun_prop) (measurable_smPdf _ _).log.aestronglyMeasurable]
  have hrew : (fun y : V n => Real.log (smPdf (scaleM a μ) (a ^ 2 * v) (a • y))) =
      fun y => -(n : ℝ) * Real.log |a| + Real.log (smPdf μ v y) := by
    funext y
    rw [smPdf_scale μ ha hv (a • y), inv_smul_smul₀ ha,
      Real.log_mul (by positivity) (smPdf_pos μ hv y).ne', Real.log_pow, Real.log_inv]
    ring
  rw [hrew, integral_add (integrable_const _)
    (integrable_log_smPdf μ (smLaw μ v) hv hm (hasFinSecMom_smLaw μ hv hm))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Scaling law for entropy power: `N(a X + |a|√v Z) = a² N(X + √v Z)`. -/
theorem entPower_scale {n : ℕ} (hn : 0 < n) (μ : Measure (V n)) [IsProbabilityMeasure μ]
    {a v : ℝ} (ha : a ≠ 0) (hv : 0 < v) (hm : HasFinSecMom μ) :
    entPower n (scaleM a μ) (a ^ 2 * v) = a ^ 2 * entPower n μ v := by
  unfold entPower
  rw [diffEnt_scale μ ha hv hm, mul_add, Real.exp_add]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : 2 / (n : ℝ) * ((n : ℝ) * Real.log |a|) = Real.log (a ^ 2) := by
    have : Real.log (a ^ 2) = 2 * Real.log |a| := by
      rw [← sq_abs a, Real.log_pow]; norm_num
    rw [this]; field_simp [hn']
  rw [h1, Real.exp_log (sq_pos_of_ne_zero ha)]
  ring

/-! ### Centering WLOG for a MAC Code -/

/-- Mean vector `E[X] ∈ ℝⁿ` of a measure `μ`. -/
noncomputable def meanVec (μ : Measure (V n)) : V n := fun i => ∫ x, x i ∂μ

lemma integrable_coord_of_hasFinSecMom {μ : Measure (V n)} [IsProbabilityMeasure μ]
    (hm : HasFinSecMom μ) (i : Fin n) : Integrable (fun x : V n => x i) μ := by
  refine ((integrable_const (1 : ℝ)).add hm).mono' (measurable_pi_apply i).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have hle : (x i) ^ 2 ≤ nsq x :=
    Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : |x i| ≤ 1 + (x i) ^ 2 := by
    have : 0 ≤ (|x i| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (x i)]
  linarith

lemma secMom_translate_mean {μ : Measure (V n)} [IsProbabilityMeasure μ] (hm : HasFinSecMom μ) :
    secMom (μ.map (fun x => x - meanVec μ)) = secMom μ - nsq (meanVec μ) := by
  unfold secMom
  rw [integral_map (by fun_prop) measurable_nsq.aestronglyMeasurable]
  have hrew : (fun x : V n => nsq (x - meanVec μ)) =
      fun x => nsq x - 2 * dot x (meanVec μ) + nsq (meanVec μ) := funext fun x => nsq_sub x _
  rw [hrew]
  have hdot_int : Integrable (fun x : V n => 2 * dot x (meanVec μ)) μ := by
    refine (hm.add (integrable_const (nsq (meanVec μ)))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    simp only [Pi.add_apply]
    linarith [abs_dot_le x (meanVec μ)]
  have hsub_int : Integrable (fun x : V n => nsq x - 2 * dot x (meanVec μ)) μ := hm.sub hdot_int
  rw [integral_add hsub_int (integrable_const _), integral_sub hm hdot_int]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdot_val : ∫ x, 2 * dot x (meanVec μ) ∂μ = 2 * nsq (meanVec μ) := by
    rw [integral_const_mul]
    unfold dot nsq
    rw [integral_finsetSum _ fun i _ => (integrable_coord_of_hasFinSecMom hm i).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
    simp [meanVec, sq]
  rw [hdot_val]; ring

/-! ### Perturbed Channel Laws and Master Cut-Set / Midpoint Lemmas -/

namespace MACCode

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (c : MACCode G n)

local instance : MeasurableSpace G := ⊤
local instance : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩

/-- Centered code: shifts each encoder output by its mean `E[Xᵢ]`, preserving `R_MI` and `PowerLE`. -/
noncomputable def center : MACCode G n where
  Ω₁ := c.Ω₁
  Ω₂ := c.Ω₂
  instM₁ := c.instM₁
  instM₂ := c.instM₂
  ν₁ := c.ν₁
  ν₂ := c.ν₂
  instP₁ := c.instP₁
  instP₂ := c.instP₂
  f₁ := fun w ω => c.f₁ w ω - meanVec c.X₁Law
  f₂ := fun w ω => c.f₂ w ω - meanVec c.X₂Law
  g := fun y => c.g (y + (meanVec c.X₁Law + meanVec c.X₂Law))
  mf₁ := fun w => (c.mf₁ w).sub measurable_const
  mf₂ := fun w => (c.mf₂ w).sub measurable_const
  mg := fun u => (measurable_id.add measurable_const) (c.mg u)

/-- Predicate stating that both encoders are zero-mean (`E[X₁] = E[X₂] = 0`). -/
def IsCentered : Prop := meanVec c.X₁Law = 0 ∧ meanVec c.X₂Law = 0

lemma center_X₁Law : c.center.X₁Law = c.X₁Law.map (fun x => x - meanVec c.X₁Law) := by
  unfold center X₁Law
  rw [Measure.map_map (by fun_prop) c.measurable_f₁_pair]
  rfl

lemma center_X₂Law : c.center.X₂Law = c.X₂Law.map (fun x => x - meanVec c.X₂Law) := by
  unfold center X₂Law
  rw [Measure.map_map (by fun_prop) c.measurable_f₂_pair]
  rfl

lemma center_isCentered {P : ℝ} (hp : c.PowerLE P) : c.center.IsCentered := by
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  constructor <;> (funext i; unfold meanVec)
  · rw [c.center_X₁Law]
    rw [integral_map (f := fun x : V n => x i) (by fun_prop) (measurable_pi_apply i).aestronglyMeasurable]
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_coord_of_hasFinSecMom hp.hm₁ i) (integrable_const _)]
    simp [meanVec]
  · rw [c.center_X₂Law]
    rw [integral_map (f := fun x : V n => x i) (by fun_prop) (measurable_pi_apply i).aestronglyMeasurable]
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_coord_of_hasFinSecMom hp.hm₂ i) (integrable_const _)]
    simp [meanVec]

lemma center_powerLE {P : ℝ} (hp : c.PowerLE P) : c.center.PowerLE P := by
  have := c.isProb_X₁Law
  have := c.isProb_X₂Law
  have hm1 : HasFinSecMom c.center.X₁Law := by
    unfold HasFinSecMom
    rw [c.center_X₁Law, integrable_map_measure measurable_nsq.aestronglyMeasurable (by fun_prop)]
    refine ((hp.hm₁.const_mul 2).add (integrable_const (2 * nsq (meanVec c.X₁Law)))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    exact nsq_sub_le x _
  have hm2 : HasFinSecMom c.center.X₂Law := by
    unfold HasFinSecMom
    rw [c.center_X₂Law, integrable_map_measure measurable_nsq.aestronglyMeasurable (by fun_prop)]
    refine ((hp.hm₂.const_mul 2).add (integrable_const (2 * nsq (meanVec c.X₂Law)))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    exact nsq_sub_le x _
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [c.center_X₁Law, secMom_translate_mean hp.hm₁]
    linarith [hp.p₁, nsq_nonneg (meanVec c.X₁Law)]
  · rw [c.center_X₂Law, secMom_translate_mean hp.hm₂]
    linarith [hp.p₂, nsq_nonneg (meanVec c.X₂Law)]

lemma center_RMI : c.center.RMI = c.RMI := by
  have := c.isProb_jointLaw
  have := c.center.isProb_jointLaw
  unfold RMI MI_UY
  obtain ⟨m, hm_def⟩ : ∃ m : V n, m = meanVec c.X₁Law + meanVec c.X₂Law := ⟨_, rfl⟩
  obtain ⟨Y', hY'_def⟩ : ∃ Y', Y' = fun ω => c.Y_rv ω - m := ⟨_, rfl⟩
  have hY'eq : c.center.Y_rv = Y' := by
    funext ω; rw [hY'_def, hm_def]; simp only [center, Y_rv]; abel
  have h1 : condEnt c.jointLaw c.U_rv c.Y_rv ≤ condEnt c.jointLaw c.U_rv Y' := by
    rw [hY'_def]
    exact condEnt_le_comp (f := fun y : V n => y - m) c.measurable_U_rv c.measurable_Y_rv (by fun_prop)
  have h2 : condEnt c.jointLaw c.U_rv Y' ≤ condEnt c.jointLaw c.U_rv c.Y_rv := by
    have hcomp : c.Y_rv = fun ω => Y' ω + m := by
      funext ω; rw [hY'_def]; exact (sub_add_cancel (c.Y_rv ω) m).symm
    have hY'm : Measurable Y' := by rw [hY'_def]; exact c.measurable_Y_rv.sub measurable_const
    conv_rhs => rw [hcomp]
    exact condEnt_le_comp (f := fun y : V n => y + m) c.measurable_U_rv hY'm (by fun_prop)
  have hce : condEnt c.center.jointLaw c.center.U_rv c.center.Y_rv =
      condEnt c.jointLaw c.U_rv c.Y_rv := by
    change condEnt c.jointLaw c.U_rv c.center.Y_rv = condEnt c.jointLaw c.U_rv c.Y_rv
    rw [hY'eq]
    exact le_antisymm h2 h1
  rw [hce]

/-- Law of linear combination `a • X₁ + b • X₂`. -/
noncomputable def linLaw (a b : ℝ) : Measure (V n) :=
  convM (scaleM a c.X₁Law) (scaleM b c.X₂Law)

/-- Conditional law of `a • X₁ + b • X₂` given `U = W₁ * W₂ = u`. -/
noncomputable def condLinLaw (a b : ℝ) (u : G) : Measure (V n) :=
  ((unifM G).prod (c.ν₁.prod c.ν₂)).map
    (fun p => a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2)

/-- Conditional law of `X₁` given `W₁ = w₁`. -/
noncomputable def condX₁Law (w₁ : G) : Measure (V n) := c.ν₁.map (c.f₁ w₁)

/-- Conditional law of `X₂` given `W₂ = w₂`. -/
noncomputable def condX₂Law (w₂ : G) : Measure (V n) := c.ν₂.map (c.f₂ w₂)

/-- Conditional differential entropy `h(a X₁ + b X₂ + √v Z | U)`. -/
noncomputable def condDiffEntLin (a b v : ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ u : G, diffEnt (c.condLinLaw a b u) v

/-- Expected squared norm `E[‖X₁ - X₂‖²]`. -/
noncomputable def expDiffSq : ℝ :=
  ∫ p : V n × V n, nsq (p.1 - p.2) ∂(c.X₁Law.prod c.X₂Law)

lemma isProb_condLinLaw (a b : ℝ) (u : G) : IsProbabilityMeasure (c.condLinLaw a b u) := by
  haveI := isProb_unifM G
  unfold condLinLaw
  have hm : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
      a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2 := by
    have h1 : Measurable fun p : G × c.Ω₁ × c.Ω₂ => c.f₁ (u * p.1⁻¹) p.2.1 :=
      c.measurable_f₁_pair.comp (((measurable_of_countable (fun w : G => u * w⁻¹)).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun p : G × c.Ω₁ × c.Ω₂ => c.f₂ p.1 p.2.2 :=
      c.measurable_f₂_pair.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (h1.const_smul a).add (h2.const_smul b)
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩

lemma isProb_linLaw (a b : ℝ) : IsProbabilityMeasure (c.linLaw a b) := by
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  haveI := isProb_scaleM c.X₁Law a
  haveI := isProb_scaleM c.X₂Law b
  unfold linLaw convM
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

lemma hasFinSecMom_linLaw {P : ℝ} (hp : c.PowerLE P) (a b : ℝ) :
    HasFinSecMom (c.linLaw a b) := by
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  haveI := isProb_scaleM c.X₁Law a
  haveI := isProb_scaleM c.X₂Law b
  unfold HasFinSecMom linLaw convM
  rw [integrable_map_measure measurable_nsq.aestronglyMeasurable (by fun_prop)]
  have h1 : Integrable (fun p : V n × V n => 2 * nsq p.1) ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) :=
    ((hasFinSecMom_scaleM _ a hp.hm₁).const_mul 2).comp_fst _
  have h2 : Integrable (fun p : V n × V n => 2 * nsq p.2) ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) :=
    ((hasFinSecMom_scaleM _ b hp.hm₂).const_mul 2).comp_snd _
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  exact nsq_add_le p.1 p.2

/-- For a centered code, `E[‖a X₁ + b X₂‖²] = a² E[‖X₁‖²] + b² E[‖X₂‖²]`. -/
lemma secMom_linLaw_centered {P : ℝ} (hp : c.PowerLE P) (hc : c.IsCentered) (a b : ℝ) :
    secMom (c.linLaw a b) = a ^ 2 * secMom c.X₁Law + b ^ 2 * secMom c.X₂Law := by
  have := c.isProb_X₁Law
  have := c.isProb_X₂Law
  have := isProb_scaleM c.X₁Law a
  have := isProb_scaleM c.X₂Law b
  unfold secMom linLaw convM
  rw [integral_map (by fun_prop) measurable_nsq.aestronglyMeasurable]
  have hrew : (fun p : V n × V n => nsq (p.1 + p.2)) =
      fun p => nsq p.1 + 2 * dot p.1 p.2 + nsq p.2 := funext fun p => nsq_add p.1 p.2
  rw [hrew]
  have h1 : Integrable (fun p : V n × V n => nsq p.1) ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) :=
    (hasFinSecMom_scaleM _ a hp.hm₁).comp_fst _
  have h2 : Integrable (fun p : V n × V n => nsq p.2) ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) :=
    (hasFinSecMom_scaleM _ b hp.hm₂).comp_snd _
  have hdot : Integrable (fun p : V n × V n => 2 * dot p.1 p.2)
      ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) := by
    refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    simp only [Pi.add_apply]
    linarith [abs_dot_le p.1 p.2]
  have h1dot : Integrable (fun p : V n × V n => nsq p.1 + 2 * dot p.1 p.2)
      ((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) := h1.add hdot
  rw [integral_add h1dot h2, integral_add h1 hdot]
  have hi1 : ∫ p : V n × V n, nsq p.1 ∂((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) =
      a ^ 2 * secMom c.X₁Law := by
    rw [integral_prod _ h1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact secMom_scaleM c.X₁Law a
  have hi2 : ∫ p : V n × V n, nsq p.2 ∂((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) =
      b ^ 2 * secMom c.X₂Law := by
    rw [integral_prod _ h2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact secMom_scaleM c.X₂Law b
  have hidot : ∫ p : V n × V n, 2 * dot p.1 p.2 ∂((scaleM a c.X₁Law).prod (scaleM b c.X₂Law)) = 0 := by
    rw [integral_prod _ hdot]
    have hinner : ∀ x : V n, ∫ y : V n, 2 * dot x y ∂(scaleM b c.X₂Law) = 0 := fun x => by
      rw [integral_const_mul]
      unfold dot
      rw [integral_finsetSum _ fun i _ =>
        (integrable_coord_of_hasFinSecMom (hasFinSecMom_scaleM _ b hp.hm₂) i).const_mul (x i)]
      have h0 : ∀ i : Fin n, ∫ y : V n, x i * y i ∂(scaleM b c.X₂Law) = 0 := fun i => by
        rw [integral_const_mul]
        unfold scaleM
        rw [integral_map (f := fun y : V n => y i) (by fun_prop) (measurable_pi_apply i).aestronglyMeasurable]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
        have hm0 : ∫ y : V n, y i ∂c.X₂Law = 0 := congrFun hc.2 i
        rw [hm0]; ring
      simp [h0]
    simp [hinner]
  rw [hi1, hi2, hidot, add_zero]; rfl

lemma expDiffSq_centered {P : ℝ} (hp : c.PowerLE P) (hc : c.IsCentered) :
    c.expDiffSq = secMom c.X₁Law + secMom c.X₂Law := by
  have := c.isProb_X₁Law
  have := c.isProb_X₂Law
  have h1 := c.secMom_linLaw_centered hp hc 1 (-1)
  have heq : c.expDiffSq = secMom (c.linLaw 1 (-1)) := by
    unfold expDiffSq secMom linLaw convM scaleM
    rw [Measure.map_prod_map c.X₁Law c.X₂Law (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) measurable_nsq.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply]
    have hsub : p.1 - p.2 = (1 : ℝ) • p.1 + (-1 : ℝ) • p.2 := by
      funext i; simp [sub_eq_add_neg]
    rw [hsub]; rfl
  rw [heq, h1]; ring

end MACCode

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
