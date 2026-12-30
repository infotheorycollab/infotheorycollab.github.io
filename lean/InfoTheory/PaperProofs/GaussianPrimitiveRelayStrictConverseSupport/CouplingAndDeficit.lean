import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.CitedInputs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lemmas 1 and 2: Gaussian Coupling with Prescribed Correlation and Deficit Monotonicity

Proves:
- **Lemma 1** (`lemma_1_unconditional`, `lemma_1_conditional`): Gaussian coupling with
  prescribed correlation `⟨V, G⟩ ≥ exp(h_n(V)) / √(2πe)` (and conditional version given `F`),
  derived from `GaussianT2` and `ConditionalGaussianT2`.
- **Lemma 2** (`lemma_2_monotone`, `lemma_2_bound`): Monotonicity of the Gaussian information
  deficit `γ ↦ ½ ln(1 + γ) - i(X; V_γ | J)` and its consequence for all `γ, γ' > 0`,
  derived from `VectorIMMSE` and the linear-estimator MMSE bound `1 / (1 + γ)`.
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators Pointwise

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Gaussian moments for `gam n 1` -/

section GaussianMoments

variable {n : ℕ}

lemma integrable_sq_gaussianReal_one : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
  have hmem : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  simpa [pow_two] using hmem.integrable_sq

lemma integrable_id_gaussianReal_one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

lemma integral_sq_gaussianReal_one : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[fun t : ℝ => t; gaussianReal 0 1] = 1 := by
    simpa using (variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

lemma integrable_coord_gam_one (i : Fin n) : Integrable (fun x : V n => x i) (gam n 1) := by
  unfold gam
  have hmp : MeasurePreserving (fun x : V n => x i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) i
  exact (hmp.integrable_comp_of_integrable integrable_id_gaussianReal_one)

lemma integrable_coord_sq_gam_one (i : Fin n) : Integrable (fun x : V n => x i ^ 2) (gam n 1) := by
  unfold gam
  have hmp : MeasurePreserving (fun x : V n => x i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) i
  exact (hmp.integrable_comp_of_integrable integrable_sq_gaussianReal_one)

lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integrable_nsq_gam_one : Integrable (nsq : V n → ℝ) (gam n 1) := by
  unfold nsq
  exact integrable_finset_sum' _ fun i _ => integrable_coord_sq_gam_one i

lemma integral_coord_gam_one (i : Fin n) : ∫ x : V n, x i ∂(gam n 1) = 0 := by
  unfold gam
  have hmp : MeasurePreserving (fun x : V n => x i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) i
  have h1 : ∫ x : V n, x i ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) =
      ∫ t : ℝ, t ∂((Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal).map
        (fun x : V n => x i)) :=
    (integral_map (φ := fun x : V n => x i) (f := fun t : ℝ => t)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [h1, hmp.map_eq]
  exact integral_id_gaussianReal

lemma integral_coord_sq_gam_one (i : Fin n) : ∫ x : V n, x i ^ 2 ∂(gam n 1) = 1 := by
  unfold gam
  have hmp : MeasurePreserving (fun x : V n => x i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) (gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) i
  have h1 : ∫ x : V n, x i ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) =
      ∫ t : ℝ, t ^ 2 ∂((Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal).map
        (fun x : V n => x i)) :=
    (integral_map (φ := fun x : V n => x i) (f := fun t : ℝ => t ^ 2)
      (measurable_pi_apply i).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable).symm
  rw [h1, hmp.map_eq]
  exact integral_sq_gaussianReal_one

lemma integral_nsq_gam_one : ∫ x : V n, nsq x ∂(gam n 1) = (n : ℝ) := by
  unfold nsq
  rw [integral_finset_sum' Finset.univ (fun i _ => integrable_coord_sq_gam_one i)]
  simp [integral_coord_sq_gam_one]

lemma integral_dot_const_gam_one (a : V n) : ∫ x : V n, dot a x ∂(gam n 1) = 0 := by
  unfold dot
  rw [integral_finset_sum' Finset.univ (fun i _ => (integrable_coord_gam_one i).const_mul (a i))]
  simp [integral_const_mul, integral_coord_gam_one]

lemma integrable_dot_const_gam_one (a : V n) : Integrable (fun x : V n => dot a x) (gam n 1) := by
  unfold dot
  exact integrable_finset_sum' _ fun i _ => (integrable_coord_gam_one i).const_mul (a i)

end GaussianMoments

/-! ### KL divergence to `γₙ` for a density with scaling -/

section DensityKL

variable {n : ℕ}

/-- Log of the standard Gaussian density `gd 1 x`. -/
lemma log_gd_one (x : V n) :
    Real.log (gd 1 x) = -((n : ℝ) / 2) * Real.log (2 * Real.pi) - nsq x / 2 := by
  unfold gd
  have h2pi : 0 < 2 * Real.pi * 1 := by positivity
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, one_div, Real.log_inv,
    Real.log_sqrt h2pi.le, Real.log_exp]
  ring

/-- Scaled measure `ν.map (c • ·)` of a density `p` has density `y ↦ c⁻ⁿ * p (c⁻¹ • y)`. -/
lemma map_smul_withDensity {p : V n → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {c : ℝ} (hc : 0 < c) :
    (volume.withDensity (fun x => ENNReal.ofReal (p x))).map (fun x : V n => c • x) =
      volume.withDensity (fun y => ENNReal.ofReal (c⁻¹ ^ n * p (c⁻¹ • y))) := by
  have hsmul : Measurable (fun x : V n => c • x) := by fun_prop
  have hinv : Measurable (fun y : V n => c⁻¹ • y) := by fun_prop
  ext s hs
  rw [Measure.map_apply hsmul hs, withDensity_apply _ (hsmul hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hsmul hs), ← lintegral_indicator hs]
  -- Change of variables on `Fin n → ℝ` via `volume.map (c • ·)`
  have hvol : (volume : Measure (V n)).map (fun x : V n => c • x) =
      ENNReal.ofReal (|c⁻¹| ^ n) • (volume : Measure (V n)) := by
    have h1 : ∀ t : Set (V n), MeasurableSet t →
        (volume : Measure (V n)) ((fun x : V n => c • x) ⁻¹' t) =
          ENNReal.ofReal (c⁻¹ ^ n) * (volume : Measure (V n)) t := by
      intro t _
      have hpre : (fun x : V n => c • x) ⁻¹' t = c⁻¹ • t := by
        ext x
        simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hx; exact ⟨c • x, hx, by simp [smul_smul, inv_mul_cancel₀ hc.ne']⟩
        · rintro ⟨y, hy, rfl⟩; simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using hy
      rw [hpre, Measure.addHaar_smul (volume : Measure (V n)) c⁻¹ t]
      simp [abs_of_pos hc]
    ext t ht
    rw [Measure.map_apply hsmul ht, h1 t ht, Measure.smul_apply, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hc)]
  have hf_meas : Measurable (fun y : V n => s.indicator (fun y => ENNReal.ofReal (p (c⁻¹ • y))) y) :=
    ((hp_meas.comp hinv).ennreal_ofReal).indicator hs
  have hcomp : (fun x : V n => ((fun x : V n => c • x) ⁻¹' s).indicator
      (fun x => ENNReal.ofReal (p x)) x) =
      fun x => (s.indicator (fun y => ENNReal.ofReal (p (c⁻¹ • y)))) (c • x) := by
    funext x
    by_cases hx : c • x ∈ s
    · have hx' : x ∈ (fun x : V n => c • x) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · have hx' : x ∉ (fun x : V n => c • x) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hcomp, ← lintegral_map hf_meas hsmul, hvol, lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ← lintegral_const_mul _ hf_meas]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c⁻¹ ^ n)]
  · simp [Set.indicator_of_notMem hy]

/-- `ν = p dx` equals `(gam n 1).withDensity (p / gd 1)`. -/
lemma withDensity_eq_gam_withDensity {ν : Measure (V n)}
    {p : V n → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (p x))) :
    ν = (gam n 1).withDensity (fun x => ENNReal.ofReal (p x / gd 1 x)) := by
  rw [hν, gam_eq_withDensity zero_lt_one]
  ext s hs
  have hm : Measurable (fun x : V n => ENNReal.ofReal (p x / gd 1 x)) :=
    (hp_meas.div (measurable_gd 1)).ennreal_ofReal
  rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gd 1).ennreal_ofReal (hm.indicator hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · have hg : 0 < gd 1 x := gd_pos zero_lt_one x
    simp only [Pi.mul_apply, Set.indicator_of_mem hx]
    rw [← ENNReal.ofReal_mul hg.le, mul_div_cancel₀ _ hg.ne']
  · simp [Pi.mul_apply, Set.indicator_of_notMem hx]

/-- KL divergence of `ν = p dx` to `gam n 1` equals
`∫ log p dν + (n/2) log(2π) + (1/2) ∫ |x|² dν`. -/
lemma klDiv_withDensity_gam_one {ν : Measure (V n)} [IsProbabilityMeasure ν]
    {p : V n → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hsq : Integrable (nsq : V n → ℝ) ν)
    (hlog : Integrable (fun x => Real.log (p x)) ν) :
    klDiv ν (gam n 1) ≠ ⊤ ∧
      (klDiv ν (gam n 1)).toReal =
        ∫ x, Real.log (p x) ∂ν + (n : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * ∫ x, nsq x ∂ν := by
  have hwd := withDensity_eq_gam_withDensity hp_meas hp_nonneg hν
  have hac : ν ≪ gam n 1 := by rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : ν.rnDeriv (gam n 1) =ᵐ[gam n 1] fun x => ENNReal.ofReal (p x / gd 1 x) := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity (gam n 1) (hp_meas.div (measurable_gd 1)).ennreal_ofReal
  have hms_pos : MeasurableSet {x : V n | ¬ 0 < p x} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hp_meas).compl
  have hp_pos_ae : ∀ᵐ x ∂ν, 0 < p x := by
    rw [ae_iff, hν, withDensity_apply _ hms_pos]
    calc ∫⁻ x in {x : V n | ¬ 0 < p x}, ENNReal.ofReal (p x)
        = ∫⁻ _x in {x : V n | ¬ 0 < p x}, (0 : ℝ≥0∞) :=
          setLIntegral_congr_fun hms_pos fun x hx => by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
      _ = 0 := by simp
  have hllr : llr ν (gam n 1) =ᵐ[ν]
      fun x => Real.log (p x) + (n : ℝ) / 2 * Real.log (2 * Real.pi) + nsq x / 2 := by
    filter_upwards [hac.ae_le hrn, hp_pos_ae] with x hrx hpx
    unfold llr
    rw [hrx, ENNReal.toReal_ofReal (div_nonneg (hp_nonneg x) (gd_pos zero_lt_one x).le),
      Real.log_div hpx.ne' (gd_pos zero_lt_one x).ne', log_gd_one]
    ring
  have h1 : Integrable (fun x => Real.log (p x) + (n : ℝ) / 2 * Real.log (2 * Real.pi)) ν :=
    hlog.add (integrable_const _)
  have hllri : Integrable (llr ν (gam n 1)) ν := by
    rw [integrable_congr hllr]
    exact h1.add (hsq.div_const 2)
  refine ⟨klDiv_ne_top hac hllri, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_add h1 (hsq.div_const 2), integral_add hlog (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_div]
  ring

end DensityKL

/-! ### Lemma 1: Gaussian coupling with prescribed correlation -/

/-- **Lemma 1 (unconditional form; Bai–Wu–Özgür 2023, Thm. 2.1)**:
if `ν` is a probability measure on `ℝⁿ` (`n > 0`) with density `p`, finite second moment, and
finite differential entropy `h_n = -(1/n) ∫ log p dν`, then (assuming `GaussianT2`) there exists
a coupling `q` of `ν` and `γₙ` with `(1/n) E_q[Vᵀ G] ≥ exp(h_n) / √(2πe)`. -/
theorem lemma_1_unconditional (hT : GaussianT2) {n : ℕ} (hn : 0 < n)
    {ν : Measure (V n)} [IsProbabilityMeasure ν]
    {p : V n → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hsq : Integrable (nsq : V n → ℝ) ν)
    (hlog : Integrable (fun x => Real.log (p x)) ν) :
    let h_n : ℝ := -(1 / (n : ℝ)) * ∫ x, Real.log (p x) ∂ν
    ∃ q : Measure (V n × V n), q.map Prod.fst = ν ∧ q.map Prod.snd = gam n 1 ∧
      Integrable (fun z : V n × V n => dot z.1 z.2) q ∧
      Real.exp h_n / Real.sqrt (2 * Real.pi * Real.exp 1) ≤
        (1 / (n : ℝ)) * ∫ z, dot z.1 z.2 ∂q := by
  intro h_n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c := Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-h_n)
  have hc : 0 < c := by positivity
  have hsmul : Measurable (fun x : V n => c • x) := by fun_prop
  have hinv : Measurable (fun y : V n => c⁻¹ • y) := by fun_prop
  set νc : Measure (V n) := ν.map (fun x => c • x)
  haveI : IsProbabilityMeasure νc :=
    ⟨by rw [Measure.map_apply hsmul MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Density of νc
  let pc : V n → ℝ := fun y => c⁻¹ ^ n * p (c⁻¹ • y)
  have hpc_meas : Measurable pc := measurable_const.mul (hp_meas.comp hinv)
  have hpc_nonneg : ∀ y, 0 ≤ pc y := fun y => mul_nonneg (by positivity) (hp_nonneg _)
  have hνc_wd : νc = volume.withDensity (fun y => ENNReal.ofReal (pc y)) := by
    rw [show νc = (volume.withDensity fun x => ENNReal.ofReal (p x)).map (fun x => c • x) by rw [← hν]]
    exact map_smul_withDensity hp_meas hp_nonneg hc
  have hsq_c : Integrable (nsq : V n → ℝ) νc := by
    rw [integrable_map_measure measurable_nsq.aestronglyMeasurable hsmul.aemeasurable]
    exact (hsq.const_mul (c ^ 2)).congr (ae_of_all _ fun x => by simp [nsq_smul])
  have hlog_c : Integrable (fun y => Real.log (pc y)) νc := by
    rw [integrable_map_measure hpc_meas.log.aestronglyMeasurable hsmul.aemeasurable]
    have hms_pos : MeasurableSet {x : V n | ¬ 0 < p x} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hp_meas).compl
    have hp_pos_ae : ∀ᵐ x ∂ν, 0 < p x := by
      rw [ae_iff, hν, withDensity_apply _ hms_pos]
      calc ∫⁻ x in {x : V n | ¬ 0 < p x}, ENNReal.ofReal (p x)
          = ∫⁻ _x in {x : V n | ¬ 0 < p x}, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun hms_pos fun x hx => by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
        _ = 0 := by simp
    have heq : (fun x : V n => Real.log (pc (c • x))) =ᵐ[ν]
        fun x => -(n : ℝ) * Real.log c + Real.log (p x) := by
      filter_upwards [hp_pos_ae] with x hpx
      dsimp [pc]
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        Real.log_mul (by positivity) hpx.ne', Real.log_pow, Real.log_inv]
      ring
    exact (integrable_congr heq).mpr ((integrable_const (-(n : ℝ) * Real.log c)).add hlog)
  -- Compute klDiv νc (gam n 1)
  obtain ⟨hfin, hkl_eq⟩ := klDiv_withDensity_gam_one hpc_meas hpc_nonneg hνc_wd hsq_c hlog_c
  -- Apply GaussianT2 to νc
  obtain ⟨qc, hqc1, hqc2, hqc_cost⟩ := hT n νc inferInstance hfin
  -- Pull back qc to coupling q of ν and gam n 1
  have hpull_m : Measurable (fun z : V n × V n => (c⁻¹ • z.1, z.2)) :=
    (hinv.comp measurable_fst).prodMk measurable_snd
  let q : Measure (V n × V n) := qc.map fun z => (c⁻¹ • z.1, z.2)
  haveI : IsProbabilityMeasure qc := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure (V n) => μ Set.univ) hqc2
    simp only [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at this
    exact this
  have hq1 : q.map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst hpull_m]
    have hcomp : (Prod.fst ∘ fun z : V n × V n => (c⁻¹ • z.1, z.2)) =
        (fun y : V n => c⁻¹ • y) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hinv measurable_fst, hqc1, Measure.map_map hinv hsmul]
    have hid : ((fun y : V n => c⁻¹ • y) ∘ fun x : V n => c • x) = id := by
      funext x; simp [smul_smul, inv_mul_cancel₀ hc.ne']
    rw [hid, Measure.map_id]
  have hq2 : q.map Prod.snd = gam n 1 := by
    rw [Measure.map_map measurable_snd hpull_m]
    exact hqc2
  have hsq1 : Integrable (fun z : V n × V n => nsq z.1) q := by
    rw [← hq1] at hsq
    exact (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_fst.aemeasurable).mp hsq
  have hsq2 : Integrable (fun z : V n × V n => nsq z.2) q := by
    have h := integrable_nsq_gam_one (n := n)
    rw [← hq2] at h
    exact (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have hdot : Integrable (fun z : V n × V n => dot z.1 z.2) q := by
    refine ((hsq1.add hsq2).div_const 2).mono' measurable_dot.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact abs_dot_le z.1 z.2
  -- Transport cost bound on q
  have hcost_q : ∫ z : V n × V n, nsq (c • z.1 - z.2) ∂q ≤ 2 * (klDiv νc (gam n 1)).toReal := by
    have hm1 : Measurable (fun z : V n × V n => nsq (c • z.1 - z.2)) :=
      measurable_nsq.comp ((hsmul.comp measurable_fst).sub measurable_snd)
    have hm2 : Measurable (fun z : V n × V n => nsq (z.1 - z.2)) :=
      measurable_nsq.comp (measurable_fst.sub measurable_snd)
    have htrans : ∫ z : V n × V n, nsq (c • z.1 - z.2) ∂q =
        ∫ z : V n × V n, nsq (z.1 - z.2) ∂qc := by
      rw [integral_map hpull_m.aemeasurable hm1.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [smul_smul, mul_inv_cancel₀ hc.ne']
    rw [htrans, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => nsq_nonneg _)
      hm2.aestronglyMeasurable]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hqc_cost
    simpa using h1
  -- Expand LHS: ∫ nsq (c z.1 - z.2) dq = c² ∫ nsq dν + n - 2 c ∫ dot dq
  have hexp : ∫ z : V n × V n, nsq (c • z.1 - z.2) ∂q =
      c ^ 2 * ∫ x, nsq x ∂ν + (n : ℝ) - 2 * c * ∫ z, dot z.1 z.2 ∂q := by
    have hpt : ∀ z : V n × V n, nsq (c • z.1 - z.2) =
        c ^ 2 * nsq z.1 - 2 * c * dot z.1 z.2 + nsq z.2 := fun z => by
      rw [nsq_sub, nsq_smul, dot_smul_left]; ring
    simp_rw [hpt]
    have hsub12 : Integrable (fun z : V n × V n => c ^ 2 * nsq z.1 - 2 * c * dot z.1 z.2) q :=
      (hsq1.const_mul (c ^ 2)).sub (hdot.const_mul (2 * c))
    rw [integral_add hsub12 hsq2, integral_sub (hsq1.const_mul (c ^ 2)) (hdot.const_mul (2 * c)),
      integral_const_mul, integral_const_mul]
    have hi1 : ∫ z : V n × V n, nsq z.1 ∂q = ∫ x, nsq x ∂ν := by
      rw [← hq1, integral_map measurable_fst.aemeasurable measurable_nsq.aestronglyMeasurable]
    have hi2 : ∫ z : V n × V n, nsq z.2 ∂q = (n : ℝ) := by
      rw [← integral_nsq_gam_one, ← hq2,
        integral_map measurable_snd.aemeasurable measurable_nsq.aestronglyMeasurable]
    rw [hi1, hi2]; ring
  -- Evaluate RHS: klDiv νc (gam n 1) in terms of h_n and ∫ nsq dν
  have hlog_eval : ∫ y, Real.log (pc y) ∂νc = -(n : ℝ) * Real.log c - (n : ℝ) * h_n := by
    rw [integral_map hsmul.aemeasurable hpc_meas.log.aestronglyMeasurable]
    have hms_pos : MeasurableSet {x : V n | ¬ 0 < p x} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hp_meas).compl
    have hp_pos_ae : ∀ᵐ x ∂ν, 0 < p x := by
      rw [ae_iff, hν, withDensity_apply _ hms_pos]
      calc ∫⁻ x in {x : V n | ¬ 0 < p x}, ENNReal.ofReal (p x)
          = ∫⁻ _x in {x : V n | ¬ 0 < p x}, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun hms_pos fun x hx => by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
        _ = 0 := by simp
    have heq : (fun x : V n => Real.log (pc (c • x))) =ᵐ[ν]
        fun x => -(n : ℝ) * Real.log c + Real.log (p x) := by
      filter_upwards [hp_pos_ae] with x hpx
      dsimp [pc]
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        Real.log_mul (by positivity) hpx.ne', Real.log_pow, Real.log_inv]
      ring
    rw [integral_congr_ae heq, integral_add (integrable_const (-(n : ℝ) * Real.log c)) hlog,
      integral_const, probReal_univ, one_smul]
    dsimp [h_n]
    field_simp [hn'.ne']
    ring
  have hsq_eval : ∫ y, nsq y ∂νc = c ^ 2 * ∫ x, nsq x ∂ν := by
    rw [integral_map hsmul.aemeasurable measurable_nsq.aestronglyMeasurable]
    simp_rw [nsq_smul, integral_const_mul]
  rw [hexp, hkl_eq, hlog_eval, hsq_eval] at hcost_q
  -- Compute log c = ½ log(2π) + ½ - h_n
  have hlogc : Real.log c = (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / 2 - h_n := by
    dsimp [c]
    have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt h2pie.le,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  rw [hlogc] at hcost_q
  -- Now hcost_q simplifies to 2 * c * ∫ dot dq ≥ 2 * n, i.e., (1/n) ∫ dot dq ≥ 1/c
  have hdot_ge : (n : ℝ) ≤ c * ∫ z, dot z.1 z.2 ∂q := by linarith
  refine ⟨q, hq1, hq2, hdot, ?_⟩
  have hinv_c : Real.exp h_n / Real.sqrt (2 * Real.pi * Real.exp 1) = c⁻¹ := by
    dsimp [c]
    rw [mul_inv, ← Real.exp_neg, neg_neg, div_eq_mul_inv, mul_comm]
  rw [hinv_c]
  have hdiv := div_le_div_of_nonneg_right hdot_ge (mul_pos hc hn').le
  calc c⁻¹ = (n : ℝ) / (c * (n : ℝ)) := by field_simp [hc.ne', hn'.ne']
    _ ≤ c * (∫ z, dot z.1 z.2 ∂q) / (c * (n : ℝ)) := hdiv
    _ = (1 / (n : ℝ)) * ∫ z, dot z.1 z.2 ∂q := by field_simp [hc.ne', hn'.ne']

lemma lintegral_compProd_comap_smul {n : ℕ} {F : Type} [MeasurableSpace F]
    (PF : Measure F) [IsProbabilityMeasure PF]
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (ηc : Kernel (F × V n) (V n)) [IsMarkovKernel ηc]
    (c : ℝ) (hsmul : Measurable (fun x : V n => c • x))
    (η : Kernel (F × V n) (V n)) [IsMarkovKernel η]
    (hη : ∀ f v, η (f, v) = ηc (f, c • v))
    (φ : V n × V n → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z : (F × V n) × V n, φ (c • z.1.2, z.2) ∂((PF ⊗ₘ κ) ⊗ₘ η) =
      ∫⁻ f, ∫⁻ y, ∫⁻ g, φ (y, g) ∂(ηc (f, y)) ∂((κ.map (fun x => c • x)) f) ∂PF := by
  have hm_cost : Measurable (fun z : (F × V n) × V n => φ (c • z.1.2, z.2)) :=
    hφ.comp ((hsmul.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hm_inner : Measurable (fun p : F × V n => ∫⁻ g, φ (c • p.2, g) ∂(η p)) :=
    Measurable.lintegral_kernel_prod_right' (κ := η) hm_cost
  rw [Measure.lintegral_compProd hm_cost, Measure.lintegral_compProd hm_inner]
  refine lintegral_congr fun f => ?_
  have hm1 : Measurable (fun p : (F × V n) × V n => φ (p.1.2, p.2)) :=
    hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable (fun p : F × V n => ∫⁻ g, φ (p.2, g) ∂(ηc p)) :=
    Measurable.lintegral_kernel_prod_right' (κ := ηc) hm1
  have hmyf : Measurable (fun y : V n => ∫⁻ g, φ (y, g) ∂(ηc (f, y))) :=
    hm2.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply κ hsmul f, lintegral_map hmyf hsmul]
  refine lintegral_congr fun v => ?_
  rw [hη f v]

/-- **Lemma 1 (conditional form; Bai–Wu–Özgür 2023, Thm. 2.3)**:
given a probability space `(F, PF)` and a Markov kernel `κ : F → P(ℝⁿ)` whose conditional laws
have densities `p f` with finite integrated second moment and finite conditional differential
entropy `h_n(V | F) = -(1/n) ∫_F ∫_V log(p f v) dκ(f)(v) dPF(f)`, there exists (assuming
`ConditionalGaussianT2`) a Markov kernel `π : F × ℝⁿ → P(ℝⁿ)` drawing `G ~ γₙ` independent of `F`
(and conditionally independent of all other variables given `(F, V)`) such that
`(1/n) E[Vᵀ G] ≥ exp(h_n(V | F)) / √(2πe)`. -/
theorem lemma_1_conditional (hCT : ConditionalGaussianT2) {n : ℕ} (hn : 0 < n)
    {F : Type} [MeasurableSpace F] (PF : Measure F) [IsProbabilityMeasure PF]
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {p : F → V n → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ f x, 0 ≤ p f x)
    (hκ : ∀ f, κ f = volume.withDensity (fun x => ENNReal.ofReal (p f x)))
    (hsq : Integrable (fun z : F × V n => nsq z.2) (PF ⊗ₘ κ))
    (hlog : Integrable (fun z : F × V n => Real.log (p z.1 z.2)) (PF ⊗ₘ κ)) :
    let h_cond : ℝ := -(1 / (n : ℝ)) * ∫ z, Real.log (p z.1 z.2) ∂(PF ⊗ₘ κ)
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂PF, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
      Real.exp h_cond / Real.sqrt (2 * Real.pi * Real.exp 1) ≤
        (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) := by
  intro h_cond
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-h_cond) :=
    ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_eq]; positivity
  have hsmul : Measurable (fun x : V n => c • x) := by fun_prop
  have hinv : Measurable (fun y : V n => c⁻¹ • y) := by fun_prop
  -- Scaled kernel κc f = (κ f).map (c • ·)
  let κc : Kernel F (V n) := κ.map (fun x => c • x)
  haveI : IsMarkovKernel κc := Kernel.IsMarkovKernel.map κ hsmul
  let pc : F → V n → ℝ := fun f y => c⁻¹ ^ n * p f (c⁻¹ • y)
  have hκc_wd : ∀ f, κc f = volume.withDensity (fun y => ENNReal.ofReal (pc f y)) := fun f => by
    rw [Kernel.map_apply _ hsmul, hκ f]
    exact map_smul_withDensity (hp_meas.comp (measurable_const.prodMk measurable_id)) (hp_nonneg f) hc
  -- Per-f integrability a.e.
  have hsq_ae : ∀ᵐ f ∂PF, Integrable (nsq : V n → ℝ) (κ f) :=
    Measure.integrable_compProd_iff hsq.aestronglyMeasurable |>.mp hsq |>.1
  have hlog_ae : ∀ᵐ f ∂PF, Integrable (fun x => Real.log (p f x)) (κ f) :=
    Measure.integrable_compProd_iff hlog.aestronglyMeasurable |>.mp hlog |>.1
  -- Compute klDiv (κc f) (gam n 1) for PF-a.e. f
  have hkl_ae : ∀ᵐ f ∂PF, klDiv (κc f) (gam n 1) ≠ ⊤ ∧
      (klDiv (κc f) (gam n 1)).toReal =
        -(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi) + (c ^ 2 / 2) * ∫ x, nsq x ∂(κ f) := by
    filter_upwards [hsq_ae, hlog_ae] with f hsqf hlogf
    have hpf_m : Measurable (p f) := hp_meas.comp (measurable_const.prodMk measurable_id)
    have hpcf_m : Measurable (pc f) := measurable_const.mul (hpf_m.comp hinv)
    have hκc_eq : κc f = (κ f).map (fun x => c • x) := Kernel.map_apply κ hsmul f
    have hsq_cf : Integrable (nsq : V n → ℝ) (κc f) := by
      rw [hκc_eq, integrable_map_measure measurable_nsq.aestronglyMeasurable hsmul.aemeasurable]
      exact (hsqf.const_mul (c ^ 2)).congr (ae_of_all _ fun x => by simp [nsq_smul])
    have hms_pos : MeasurableSet {x : V n | ¬ 0 < p f x} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hpf_m).compl
    have hp_pos_ae : ∀ᵐ x ∂(κ f), 0 < p f x := by
      rw [ae_iff, hκ f, withDensity_apply _ hms_pos]
      calc ∫⁻ x in {x : V n | ¬ 0 < p f x}, ENNReal.ofReal (p f x)
          = ∫⁻ _x in {x : V n | ¬ 0 < p f x}, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun hms_pos fun x hx => by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
        _ = 0 := by simp
    have hlog_eq_ae : (fun x : V n => Real.log (pc f (c • x))) =ᵐ[κ f]
        fun x => -(n : ℝ) * Real.log c + Real.log (p f x) := by
      filter_upwards [hp_pos_ae] with x hpx
      dsimp [pc]
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        Real.log_mul (by positivity) hpx.ne', Real.log_pow, Real.log_inv]
      ring
    have hlog_cf : Integrable (fun y => Real.log (pc f y)) (κc f) := by
      rw [hκc_eq, integrable_map_measure hpcf_m.log.aestronglyMeasurable hsmul.aemeasurable]
      exact (integrable_congr hlog_eq_ae).mpr ((integrable_const (-(n : ℝ) * Real.log c)).add hlogf)
    obtain ⟨hfinf, hkle⟩ := klDiv_withDensity_gam_one hpcf_m
      (fun y => mul_nonneg (by positivity) (hp_nonneg f _)) (hκc_wd f) hsq_cf hlog_cf
    refine ⟨hfinf, ?_⟩
    rw [hkle, hκc_eq, integral_map hsmul.aemeasurable hpcf_m.log.aestronglyMeasurable,
      integral_map hsmul.aemeasurable measurable_nsq.aestronglyMeasurable,
      integral_congr_ae hlog_eq_ae, integral_add (integrable_const (-(n : ℝ) * Real.log c)) hlogf,
      integral_const, probReal_univ, one_smul]
    simp_rw [nsq_smul, integral_const_mul]
    ring
  -- Integrated KL is finite and equals the expected value
  have hint1_f : Integrable (fun f => ∫ x, Real.log (p f x) ∂(κ f)) PF :=
    hlog.integral_compProd
  have hint2_f : Integrable (fun f => ∫ x, nsq x ∂(κ f)) PF :=
    hsq.integral_compProd
  have hint_kl_real : Integrable (fun f => -(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f) +
      (n : ℝ) / 2 * Real.log (2 * Real.pi) + (c ^ 2 / 2) * ∫ x, nsq x ∂(κ f)) PF :=
    ((((integrable_const _).add hint1_f).add (integrable_const _)).add (hint2_f.const_mul _))
  have hkl_int_ne_top : (∫⁻ f, klDiv (κc f) (gam n 1) ∂PF) ≠ ⊤ := by
    have hle : ∀ᵐ f ∂PF, klDiv (κc f) (gam n 1) ≤
        ‖-(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi) + (c ^ 2 / 2) * ∫ x, nsq x ∂(κ f)‖ₑ := by
      filter_upwards [hkl_ae] with f ⟨hfinf, hkle⟩
      rw [← hkle, Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfinf]
    exact ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae hle) hint_kl_real.hasFiniteIntegral)
  -- Apply ConditionalGaussianT2 to κc
  obtain ⟨ηc, hηc, hmarg_c, hcost_c⟩ := hCT n F PF κc hkl_int_ne_top
  -- Pull back ηc to η (f, v) := ηc (f, c • v)
  let η : Kernel (F × V n) (V n) :=
    ηc.comap (fun p : F × V n => (p.1, c • p.2)) (measurable_fst.prodMk (hsmul.comp measurable_snd))
  have : IsMarkovKernel η := inferInstance
  refine ⟨η, inferInstance, ?_, ?_⟩
  · filter_upwards [hmarg_c] with f hf
    have hηcm : Measurable (fun y : V n => ηc (f, y)) :=
      ηc.measurable.comp (measurable_const.prodMk measurable_id)
    have hbind : (κ f).bind (fun v => η (f, v)) = (κc f).bind (fun y => ηc (f, y)) := by
      rw [Kernel.map_apply _ hsmul, Measure.bind_map hsmul.aemeasurable hηcm.aemeasurable]
      rfl
    rw [hbind, hf]
  · -- Transport cost bound on (PF ⊗ₘ κ) ⊗ₘ η
    have hm_cost : Measurable (fun z : (F × V n) × V n => nsq (c • z.1.2 - z.2)) :=
      measurable_nsq.comp ((hsmul.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)
    have hcost_real : ∫ z : (F × V n) × V n, nsq (c • z.1.2 - z.2) ∂((PF ⊗ₘ κ) ⊗ₘ η) ≤
        2 * (∫⁻ f, klDiv (κc f) (gam n 1) ∂PF).toReal := by
      have hlint_eq : ∫⁻ z : (F × V n) × V n, ENNReal.ofReal (nsq (c • z.1.2 - z.2))
          ∂((PF ⊗ₘ κ) ⊗ₘ η) =
          ∫⁻ f, ∫⁻ y, ∫⁻ g, ENNReal.ofReal (nsq (y - g)) ∂(ηc (f, y)) ∂(κc f) ∂PF :=
        lintegral_compProd_comap_smul PF κ ηc c hsmul η (fun _ _ => rfl)
          (fun p : V n × V n => ENNReal.ofReal (nsq (p.1 - p.2)))
          ((measurable_nsq.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => nsq_nonneg _)
        hm_cost.aestronglyMeasurable, hlint_eq]
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hkl_int_ne_top) hcost_c
      simpa using h1
    -- Evaluate ∫⁻ klDiv
    have hkl_toReal : (∫⁻ f, klDiv (κc f) (gam n 1) ∂PF).toReal =
        -(n : ℝ) * Real.log c - (n : ℝ) * h_cond +
          (n : ℝ) / 2 * Real.log (2 * Real.pi) + (c ^ 2 / 2) * ∫ z, nsq z.2 ∂(PF ⊗ₘ κ) := by
      have hae_eq : (fun f => klDiv (κc f) (gam n 1)) =ᵐ[PF]
          fun f => ENNReal.ofReal (-(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f) +
            (n : ℝ) / 2 * Real.log (2 * Real.pi) + (c ^ 2 / 2) * ∫ x, nsq x ∂(κ f)) := by
        filter_upwards [hkl_ae] with f ⟨hfinf, hkle⟩
        rw [← hkle, ENNReal.ofReal_toReal hfinf]
      rw [lintegral_congr_ae hae_eq,
        ← integral_eq_lintegral_of_nonneg_ae (by
          filter_upwards [hkl_ae] with f ⟨_, hkle⟩
          rw [← hkle]; exact ENNReal.toReal_nonneg) hint_kl_real.aestronglyMeasurable]
      have ha1 : Integrable (fun f => -(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f)) PF :=
        (integrable_const _).add hint1_f
      have ha2 : Integrable (fun f => -(n : ℝ) * Real.log c + ∫ x, Real.log (p f x) ∂(κ f) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi)) PF := ha1.add (integrable_const _)
      rw [integral_add ha2 (hint2_f.const_mul _), integral_add ha1 (integrable_const _),
        integral_add (integrable_const _) hint1_f, integral_const, integral_const, probReal_univ,
        one_smul, one_smul, integral_const_mul,
        ← Measure.integral_compProd hlog, ← Measure.integral_compProd hsq]
      dsimp [h_cond]
      field_simp [hn'.ne']
      ring
    -- Integrability of nsq z.1.2, nsq z.2, and dot z.1.2 z.2 on (PF ⊗ₘ κ) ⊗ₘ η
    have hsq1 : Integrable (fun z : (F × V n) × V n => nsq z.1.2) ((PF ⊗ₘ κ) ⊗ₘ η) := by
      have hm := Measure.fst_compProd (PF ⊗ₘ κ) η
      rw [← hm] at hsq
      exact (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable
        measurable_fst.aemeasurable).mp hsq
    have hG_marg : ((PF ⊗ₘ κ) ⊗ₘ η).map Prod.snd = gam n 1 := by
      ext s hs
      rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs)]
      have hpre : ∀ a : F × V n, Prod.mk a ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ => rfl
      simp_rw [hpre]
      rw [Measure.lintegral_compProd (Kernel.measurable_coe _ hs)]
      have hcongr : (fun f => ∫⁻ v, η (f, v) s ∂(κ f)) =ᵐ[PF] fun _ => gam n 1 s := by
        filter_upwards [hmarg_c] with f hf
        have hηcm : Measurable (fun y : V n => ηc (f, y)) :=
          ηc.measurable.comp (measurable_const.prodMk measurable_id)
        have hηm : Measurable (fun v : V n => η (f, v)) :=
          η.measurable.comp (measurable_const.prodMk measurable_id)
        have hbind : (κ f).bind (fun v => η (f, v)) = gam n 1 := by
          have : (κ f).bind (fun v => η (f, v)) = (κc f).bind (fun y => ηc (f, y)) := by
            rw [Kernel.map_apply _ hsmul, Measure.bind_map hsmul.aemeasurable hηcm.aemeasurable]
            rfl
          rw [this, hf]
        rw [← hbind, Measure.bind_apply hs hηm.aemeasurable]
      rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
    have hsq2 : Integrable (fun z : (F × V n) × V n => nsq z.2) ((PF ⊗ₘ κ) ⊗ₘ η) := by
      have h := integrable_nsq_gam_one (n := n)
      rw [← hG_marg] at h
      exact (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_snd.aemeasurable).mp h
    have hdot_m : Measurable (fun z : (F × V n) × V n => dot z.1.2 z.2) :=
      measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hdot : Integrable (fun z : (F × V n) × V n => dot z.1.2 z.2) ((PF ⊗ₘ κ) ⊗ₘ η) := by
      refine ((hsq1.add hsq2).div_const 2).mono' hdot_m.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]; exact abs_dot_le z.1.2 z.2
    -- Expand LHS
    have hexp : ∫ z : (F × V n) × V n, nsq (c • z.1.2 - z.2) ∂((PF ⊗ₘ κ) ⊗ₘ η) =
        c ^ 2 * ∫ z, nsq z.2 ∂(PF ⊗ₘ κ) + (n : ℝ) -
          2 * c * ∫ z, dot z.1.2 z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) := by
      have hpt : ∀ z : (F × V n) × V n, nsq (c • z.1.2 - z.2) =
          c ^ 2 * nsq z.1.2 - 2 * c * dot z.1.2 z.2 + nsq z.2 := fun z => by
        rw [nsq_sub, nsq_smul, dot_smul_left]; ring
      simp_rw [hpt]
      have hsub12 : Integrable (fun z : (F × V n) × V n => c ^ 2 * nsq z.1.2 - 2 * c * dot z.1.2 z.2)
          ((PF ⊗ₘ κ) ⊗ₘ η) := (hsq1.const_mul (c ^ 2)).sub (hdot.const_mul (2 * c))
      rw [integral_add hsub12 hsq2, integral_sub (hsq1.const_mul (c ^ 2)) (hdot.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
      have hi1 : ∫ z : (F × V n) × V n, nsq z.1.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) =
          ∫ z, nsq z.2 ∂(PF ⊗ₘ κ) := by
        have hm := Measure.fst_compProd (PF ⊗ₘ κ) η
        conv_rhs => rw [← hm]
        exact (integral_map (φ := Prod.fst) (f := fun z : F × V n => nsq z.2)
          measurable_fst.aemeasurable (measurable_nsq.comp measurable_snd).aestronglyMeasurable).symm
      have hi2 : ∫ z : (F × V n) × V n, nsq z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) = (n : ℝ) := by
        rw [← integral_nsq_gam_one, ← hG_marg,
          integral_map measurable_snd.aemeasurable measurable_nsq.aestronglyMeasurable]
      rw [hi1, hi2]; ring
    rw [hexp, hkl_toReal] at hcost_real
    have hlogc : Real.log c = (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / 2 - h_cond := by
      rw [hc_eq]
      have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt h2pie.le,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    rw [hlogc] at hcost_real
    have hdot_ge : (n : ℝ) ≤ c * ∫ z, dot z.1.2 z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) := by linarith
    have hinv_c : Real.exp h_cond / Real.sqrt (2 * Real.pi * Real.exp 1) = c⁻¹ := by
      rw [hc_eq]
      rw [mul_inv, ← Real.exp_neg, neg_neg, div_eq_mul_inv, mul_comm]
    rw [hinv_c]
    have hdiv := div_le_div_of_nonneg_right hdot_ge (mul_pos hc hn').le
    calc c⁻¹ = (n : ℝ) / (c * (n : ℝ)) := by field_simp [hc.ne', hn'.ne']
      _ ≤ c * (∫ z, dot z.1.2 z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η)) / (c * (n : ℝ)) := hdiv
      _ = (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((PF ⊗ₘ κ) ⊗ₘ η) := by field_simp [hc.ne', hn'.ne']

/-! ### Lemma 2: Monotonicity of the Gaussian information deficit -/

section Lemma2

/-- Linear estimator bound on `awgnMMSE`: for any probability law `μ` on `ℝⁿ` with finite second
moment, `awgnMMSE μ γ ≤ (∫ nsq dμ + γ * n) / (1 + γ)²` — and when `∫ nsq dμ ≤ n`,
`awgnMMSE μ γ ≤ n / (1 + γ)`. -/
lemma awgnMMSE_le_linear {n : ℕ} {μ : Measure (V n)} [IsProbabilityMeasure μ]
    (hsq : Integrable (nsq : V n → ℝ) μ) {γ : ℝ} (hγ : 0 ≤ γ) :
    awgnMMSE μ γ ≤ (∫ x, nsq x ∂μ + γ * (n : ℝ)) / (1 + γ) ^ 2 := by
  set c := Real.sqrt γ / (1 + γ)
  have h1g : 0 < 1 + γ := by linarith
  have hbdd : BddBelow {e : ℝ | ∃ est : V n → V n, Measurable est ∧
      Integrable (fun p => nsq (p.1 - est p.2)) (awgnJoint μ γ) ∧
      e = ∫ p, nsq (p.1 - est p.2) ∂(awgnJoint μ γ)} := by
    refine ⟨0, ?_⟩
    rintro e ⟨est, _, _, rfl⟩
    exact integral_nonneg fun p => nsq_nonneg _
  have hmap : Measurable (fun p : V n × V n => (p.1, Real.sqrt γ • p.1 + p.2)) := by fun_prop
  have hfun : Measurable (fun p : V n × V n => nsq (p.1 - c • p.2)) := by fun_prop
  -- Pointwise expansion: x - c (√γ x + g) = (1 - c √γ) x - c g
  have hexp : ∀ p : V n × V n,
      nsq (p.1 - c • (Real.sqrt γ • p.1 + p.2)) =
        (1 - c * Real.sqrt γ) ^ 2 * nsq p.1 -
          2 * (1 - c * Real.sqrt γ) * c * dot p.1 p.2 + c ^ 2 * nsq p.2 := by
    intro p
    have hvec : p.1 - c • (Real.sqrt γ • p.1 + p.2) = (1 - c * Real.sqrt γ) • p.1 - c • p.2 := by
      ext i; simp; ring
    rw [hvec, nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right]
    ring
  have hint1 : Integrable (fun p : V n × V n => (1 - c * Real.sqrt γ) ^ 2 * nsq p.1)
      (μ.prod (gam n 1)) :=
    (hsq.comp_fst (gam n 1)).const_mul _
  have hint3 : Integrable (fun p : V n × V n => c ^ 2 * nsq p.2) (μ.prod (gam n 1)) :=
    (integrable_nsq_gam_one.comp_snd μ).const_mul _
  have hint_dot : Integrable (fun p : V n × V n => dot p.1 p.2) (μ.prod (gam n 1)) := by
    refine ((hsq.comp_fst (gam n 1)).add (integrable_nsq_gam_one.comp_snd μ) |>.div_const 2).mono'
      measurable_dot.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]; exact abs_dot_le p.1 p.2
  have hint2 : Integrable (fun p : V n × V n => 2 * (1 - c * Real.sqrt γ) * c * dot p.1 p.2)
      (μ.prod (gam n 1)) := hint_dot.const_mul _
  have hsub12 : Integrable (fun p : V n × V n =>
      (1 - c * Real.sqrt γ) ^ 2 * nsq p.1 - 2 * (1 - c * Real.sqrt γ) * c * dot p.1 p.2)
      (μ.prod (gam n 1)) := hint1.sub hint2
  have hRisk : Integrable (fun p : V n × V n => nsq (p.1 - c • p.2)) (awgnJoint μ γ) := by
    unfold awgnJoint
    refine (integrable_map_measure hfun.aestronglyMeasurable hmap.aemeasurable).2 ?_
    exact (hsub12.add hint3).congr (ae_of_all _ fun p => (hexp p).symm)
  refine le_trans (csInf_le hbdd ⟨fun v => c • v, by fun_prop, hRisk, rfl⟩) ?_
  -- Evaluate the risk of the finite-risk linear estimator.
  unfold awgnJoint
  rw [integral_map hmap.aemeasurable hfun.aestronglyMeasurable]
  simp_rw [hexp]
  rw [integral_add hsub12 hint3, integral_sub hint1 hint2]
  -- Evaluate each of the three integrals via Fubini
  have hi1 : ∫ p : V n × V n, (1 - c * Real.sqrt γ) ^ 2 * nsq p.1 ∂(μ.prod (gam n 1)) =
      (1 - c * Real.sqrt γ) ^ 2 * ∫ x, nsq x ∂μ := by
    rw [integral_const_mul, integral_prod _ (hsq.comp_fst (gam n 1))]
    simp
  have hi2 : ∫ p : V n × V n, 2 * (1 - c * Real.sqrt γ) * c * dot p.1 p.2 ∂(μ.prod (gam n 1)) = 0 := by
    rw [integral_const_mul, integral_prod _ hint_dot]
    simp [integral_dot_const_gam_one]
  have hi3 : ∫ p : V n × V n, c ^ 2 * nsq p.2 ∂(μ.prod (gam n 1)) = c ^ 2 * (n : ℝ) := by
    rw [integral_const_mul, integral_prod _ (integrable_nsq_gam_one.comp_snd μ)]
    simp [integral_nsq_gam_one]
  rw [hi1, hi2, hi3, sub_zero]
  have hc1 : 1 - c * Real.sqrt γ = 1 / (1 + γ) := by
    dsimp [c]
    have hsqg : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ
    field_simp [h1g.ne']
    linarith
  have hc2 : c ^ 2 = γ / (1 + γ) ^ 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hγ]
  rw [hc1, hc2]
  field_simp [h1g.ne']
  ring_nf; rfl

lemma awgnMMSE_nonneg {n : ℕ} (μ : Measure (V n)) (γ : ℝ) : 0 ≤ awgnMMSE μ γ := by
  unfold awgnMMSE
  by_cases hne : {e : ℝ | ∃ est : V n → V n, Measurable est ∧
      Integrable (fun p => nsq (p.1 - est p.2)) (awgnJoint μ γ) ∧
      e = ∫ p, nsq (p.1 - est p.2) ∂(awgnJoint μ γ)}.Nonempty
  · refine le_csInf hne ?_
    rintro e ⟨est, _, _, rfl⟩
    exact integral_nonneg fun p => nsq_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Per-letter conditional mutual information `i(X; V_γ | J)` for a finite-weight mixture
of conditional laws `μ_j` of `X` given `J = j`. -/
noncomputable def condAwgnMI {n : ℕ} {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (μ : κ → Measure (V n)) (γ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, w j * awgnMI (μ j) γ

/-- **Lemma 2 (Monotonicity of the Gaussian information deficit)**:
for any finite-weight mixture `(w_j, μ_j)` with `∑ w_j = 1`, `w_j ≥ 0`, and average power
`∑ w_j ∫ |x|² dμ_j ≤ n`, assuming `VectorIMMSE`:
1. `γ ↦ ½ ln(1 + γ) - i(X; V_γ | J)` is nondecreasing on `[0, ∞)`;
2. `γ ↦ i(X; V_γ | J)` is nondecreasing on `[0, ∞)`;
3. for all `γ, γ' ≥ 0`,
   `i(X; V_γ | J) ≥ ½ ln(1 + min γ γ') - ½ ln(1 + γ') + i(X; V_{γ'} | J)`. -/
lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const (c := (0 : ℝ))
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem lemma_2 (hIM : VectorIMMSE) {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (μ : κ → Measure (V n)) [∀ j, IsProbabilityMeasure (μ j)]
    (hsq : ∀ j, Integrable (nsq : V n → ℝ) (μ j))
    (hpow : ∑ j, w j * ∫ x, nsq x ∂(μ j) ≤ (n : ℝ)) :
    MonotoneOn (fun γ => (1 / 2 : ℝ) * Real.log (1 + γ) - condAwgnMI w μ γ) (Set.Ici 0) ∧
    MonotoneOn (condAwgnMI w μ) (Set.Ici 0) ∧
    ∀ γ γ' : ℝ, 0 ≤ γ → 0 ≤ γ' →
      (1 / 2 : ℝ) * Real.log (1 + min γ γ') - (1 / 2 : ℝ) * Real.log (1 + γ') +
        condAwgnMI w μ γ' ≤ condAwgnMI w μ γ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Integral representation of condAwgnMI
  have hint_rep : ∀ γ : ℝ, 0 ≤ γ →
      condAwgnMI w μ γ = (1 / (2 * (n : ℝ))) *
        ∫ s in (0 : ℝ)..γ, (∑ j, w j * awgnMMSE (μ j) s) := by
    intro γ hγ
    unfold condAwgnMI
    have hint_j : ∀ j, IntervalIntegrable (fun s => w j * awgnMMSE (μ j) s) volume 0 γ := by
      intro j
      have hant := (hIM n (μ j) inferInstance (hsq j)).2
      exact (hant.mono (fun s hs => by
        simp only [Set.uIcc_of_le hγ, Set.mem_Icc] at hs
        exact hs.1) |>.intervalIntegrable).const_mul (w j)
    rw [intervalIntegral_finset_sum' Finset.univ fun j _ => hint_j j]
    simp_rw [intervalIntegral.integral_const_mul, (hIM n (μ _) inferInstance (hsq _)).1 γ hγ]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- Pointwise bounds on the integrand: 0 ≤ (1/n) ∑ w_j mmse_j(s) ≤ 1 / (1 + s)
  have hpt_nonneg : ∀ s : ℝ, 0 ≤ ∑ j, w j * awgnMMSE (μ j) s := fun s =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (awgnMMSE_nonneg (μ j) s)
  have hpt_le : ∀ s : ℝ, 0 ≤ s → ∑ j, w j * awgnMMSE (μ j) s ≤ (n : ℝ) / (1 + s) := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    calc ∑ j, w j * awgnMMSE (μ j) s
        ≤ ∑ j, w j * ((∫ x, nsq x ∂(μ j) + s * (n : ℝ)) / (1 + s) ^ 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (awgnMMSE_le_linear (hsq j) hs) (hw0 j)
      _ = (∑ j, w j * ∫ x, nsq x ∂(μ j) + (∑ j, w j) * (s * (n : ℝ))) / (1 + s) ^ 2 := by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ ((n : ℝ) + 1 * (s * (n : ℝ))) / (1 + s) ^ 2 := by
          rw [hw1]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (n : ℝ) / (1 + s) := by field_simp [h1s.ne']
  -- Integrability on [γ1, γ2]
  have hint_sum : ∀ γ1 γ2 : ℝ, 0 ≤ γ1 → γ1 ≤ γ2 →
      IntervalIntegrable (fun s => ∑ j, w j * awgnMMSE (μ j) s) volume γ1 γ2 := by
    intro γ1 γ2 hγ1 h12
    refine intervalIntegrable_finset_sum' Finset.univ fun j _ => ?_
    have hant := (hIM n (μ j) inferInstance (hsq j)).2
    exact (hant.mono (fun s hs => by
      simp only [Set.uIcc_of_le h12, Set.mem_Icc] at hs
      exact le_trans hγ1 hs.1) |>.intervalIntegrable).const_mul (w j)
  -- Increment formula
  have hinc : ∀ γ1 γ2 : ℝ, 0 ≤ γ1 → γ1 ≤ γ2 →
      condAwgnMI w μ γ2 - condAwgnMI w μ γ1 =
        (1 / (2 * (n : ℝ))) * ∫ s in γ1..γ2, (∑ j, w j * awgnMMSE (μ j) s) := by
    intro γ1 γ2 hγ1 h12
    rw [hint_rep γ2 (le_trans hγ1 h12), hint_rep γ1 hγ1, ← mul_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_sum 0 γ1 le_rfl hγ1)
        (hint_sum γ1 γ2 hγ1 h12)]
    ring
  -- Part 2: monotonicity of condAwgnMI
  have hmono_mi : MonotoneOn (condAwgnMI w μ) (Set.Ici 0) := by
    intro γ1 hγ1 γ2 hγ2 h12
    have hdiff := hinc γ1 γ2 hγ1 h12
    have hnn : 0 ≤ ∫ s in γ1..γ2, (∑ j, w j * awgnMMSE (μ j) s) :=
      intervalIntegral.integral_nonneg h12 fun s _ => hpt_nonneg s
    have : 0 ≤ (1 / (2 * (n : ℝ))) * ∫ s in γ1..γ2, (∑ j, w j * awgnMMSE (μ j) s) := by positivity
    linarith
  -- Part 1: monotonicity of deficit
  have hmono_def : MonotoneOn (fun γ => (1 / 2 : ℝ) * Real.log (1 + γ) - condAwgnMI w μ γ)
      (Set.Ici 0) := by
    intro γ1 hγ1 γ2 hγ2 h12
    have hγ1' : 0 ≤ γ1 := hγ1
    have hdiff := hinc γ1 γ2 hγ1' h12
    have hint_inv : IntervalIntegrable (fun s : ℝ => (n : ℝ) / (1 + s)) volume γ1 γ2 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun s hs => ?_
      simp only [Set.uIcc_of_le h12, Set.mem_Icc] at hs
      have hpos : 0 < 1 + s := by linarith [hγ1', hs.1]
      exact hpos.ne'
    have hint_le : ∫ s in γ1..γ2, (∑ j, w j * awgnMMSE (μ j) s) ≤
        ∫ s in γ1..γ2, ((n : ℝ) / (1 + s)) := by
      refine intervalIntegral.integral_mono_on h12 (hint_sum γ1 γ2 hγ1' h12) hint_inv fun s hs => ?_
      exact hpt_le s (le_trans hγ1' hs.1)
    have hlog_int : ∫ s in γ1..γ2, ((n : ℝ) / (1 + s)) =
        (n : ℝ) * (Real.log (1 + γ2) - Real.log (1 + γ1)) := by
      have hderiv : ∀ s ∈ Set.uIcc γ1 γ2,
          HasDerivAt (fun x : ℝ => (n : ℝ) * Real.log (1 + x)) ((n : ℝ) / (1 + s)) s := by
        intro s hs
        simp only [Set.uIcc_of_le h12, Set.mem_Icc] at hs
        have hpos : 0 < 1 + s := by linarith [hγ1', hs.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
        have h2 := (h1.log hpos.ne').const_mul (n : ℝ)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [hlog_int] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
    have hsimp : 1 / (2 * (n : ℝ)) * ((n : ℝ) * (Real.log (1 + γ2) - Real.log (1 + γ1))) =
        (1 / 2 : ℝ) * Real.log (1 + γ2) - (1 / 2 : ℝ) * Real.log (1 + γ1) := by
      field_simp [hn'.ne']
    linarith
  -- Part 3: consequence for all γ, γ' ≥ 0
  refine ⟨hmono_def, hmono_mi, fun γ γ' hγ hγ' => ?_⟩
  rcases le_total γ γ' with hle | hle
  · rw [min_eq_left hle]
    have h := hmono_def hγ hγ' hle
    dsimp only at h
    linarith
  · rw [min_eq_right hle]
    have h := hmono_mi hγ' hγ hle
    linarith

end Lemma2

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
