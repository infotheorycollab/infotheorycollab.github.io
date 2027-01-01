import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealFoldedDensity
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DeterminantTails
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory Matrix Set Function
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private theorem real_gaussian_positive_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ioi 0) + gaussianReal 0 v (Ioi 0) = 1 := by
  let μ := gaussianReal 0 v
  have hn : μ.map (fun x : ℝ => -x) = μ := by
    dsimp [μ]
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := v))
  have hnegative : μ (Iio 0) = μ (Ioi 0) := by
    calc
      _ = μ ((fun x : ℝ => -x) ⁻¹' Ioi 0) := by
        congr 1
        ext x
        simp
      _ = μ (Ioi 0) := by rw [← Measure.map_apply measurable_neg measurableSet_Ioi, hn]
  have hz : μ ({0} : Set ℝ) = 0 := gaussianReal_absolutelyContinuous 0 hv (measure_singleton 0)
  have hc : μ ({0} : Set ℝ)ᶜ = 1 := by
    rw [measure_compl (measurableSet_singleton 0) (by simp [hz]), measure_univ, hz, tsub_zero]
  have hu : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hdis : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    refine Set.disjoint_left.mpr fun x hl hr => ?_
    exact (not_lt_of_ge (le_of_lt (show x < (0 : ℝ) from hl))) (show (0 : ℝ) < x from hr)
  rw [← hu, measure_union hdis measurableSet_Ioi, hnegative] at hc
  exact hc

private theorem real_halfNormal_lintegral_one {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ a : ℝ in Ioi 0, (2 : ℝ≥0∞) * gaussianPDF 0 v a ∂volume = 1 := by
  have hf : Measurable (gaussianPDF 0 v) := (measurable_gaussianPDFReal 0 v).ennreal_ofReal
  have H := withDensity_apply (μ := (volume : Measure ℝ)) (gaussianPDF 0 v) (measurableSet_Ioi (a := 0))
  rw [← gaussianReal_of_var_ne_zero 0 hv] at H
  rw [lintegral_const_mul _ hf, ← H, two_mul]
  exact real_gaussian_positive_half hv

/-- The magnitude reference used in the real converse is a probability distribution. -/
noncomputable def realHalfNormalReference (d : ℕ) : Measure (Fin d → ℝ) :=
  (volume.restrict (realMagnitudeOrthant d)).withDensity (fun a => ENNReal.ofReal (realHalfNormalDensity a))

theorem isProbabilityMeasure_realHalfNormalReference {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (realHalfNormalReference d) := by
  let v : ℝ≥0 := d
  have hv₀ : 0 < (v : ℝ) := by dsimp [v]; positivity
  have hv : v ≠ 0 := by exact_mod_cast hv₀.ne'
  have hD (a : Fin d → ℝ) :
      ENNReal.ofReal (realHalfNormalDensity a) =
        ∏ i : Fin d, (2 : ℝ≥0∞) * gaussianPDF 0 v (a i) := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hπ : 0 < 2 * Real.pi * (d : ℝ) := by positivity
    have hroot : (Real.sqrt (2 * Real.pi * (d : ℝ)))⁻¹ =
        (2 * Real.pi * (d : ℝ)) ^ (-((1 : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hπ.le]
    have hsum : ∑ i : Fin d, (-a i ^ 2) / (2 * (d : ℝ)) =
        -(realEnergy a / (2 * (d : ℝ))) := by
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, realEnergy]
    have hpdf (i : Fin d) : (2 : ℝ≥0∞) * gaussianPDF 0 v (a i) =
        ENNReal.ofReal ((2 : ℝ) * gaussianPDFReal 0 v (a i)) := by
      rw [gaussianPDF, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [hpdf]
    rw [← ENNReal.ofReal_prod_of_nonneg (f := fun i : Fin d => 2 * gaussianPDFReal 0 v (a i))
      (fun i _ => mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, v, NNReal.coe_natCast, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    rw [hsum, hroot, ← Real.rpow_mul_natCast hπ.le]
    unfold realHalfNormalDensity
    have hpow : -((d : ℝ) / 2) = -(1 / 2 : ℝ) * (d : ℝ) := by ring
    rw [hpow]
    ring
  have hO : realMagnitudeOrthant d = (Set.univ : Set (Fin d)).pi (fun _ => Ioi (0 : ℝ)) := by
    ext a
    simp [realMagnitudeOrthant]
  constructor
  change ((volume.restrict (realMagnitudeOrthant d)).withDensity
    (fun a => ENNReal.ofReal (realHalfNormalDensity a))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hD]
  rw [hO, volume_pi, Measure.restrict_pi_pi]
  let g (_ : Fin d) (x : ℝ) : ℝ≥0∞ := 2 * gaussianPDF 0 v x
  have hg (i : Fin d) : Measurable (g i) :=
    measurable_const.mul (show Measurable (gaussianPDF 0 v) from (measurable_gaussianPDFReal 0 v).ennreal_ofReal)
  change (∫⁻ w, ∏ i : Fin d, g i (w i) ∂(Measure.pi (fun _ : Fin d =>
    (volume : Measure ℝ).restrict (Ioi 0)))) = 1
  rw [lintegral_pi_prod_fin _ g hg]
  simp only [g, real_halfNormal_lintegral_one hv, Finset.prod_const_one]

/-- Recover the observation coordinates from their positive magnitudes and binary signs. -/
theorem realMagnitudeSign_signed_input {d : ℕ} (a : Fin d → ℝ) (s : Fin d → Fin 2)
    (ha : a ∈ realMagnitudeOrthant d) :
    realMagnitudeSign (fun i => realSignValue (s i) * a i) = (a,s) := by
  apply Prod.ext
  · funext i
    exact abs_mul_realSignValue (s i) (ha i).le
  · funext i
    exact signBit_realSignValue_mul (s i) (ha i)

/-- The likelihood event for a fixed design, expressed in the observed and sign coordinates. -/
noncomputable def realFoldedLikelihoodEvent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Set ((Fin d → ℝ) × (Fin d → Fin 2)) :=
  {p | p.1 ∈ realMagnitudeOrthant d ∧
    (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2 ≤ Real.log |A.det| ∧
    realEnergy p.1 / (2 * (d : ℝ)) -
      realEnergy (A⁻¹ *ᵥ fun i => realSignValue (p.2 i) * p.1 i) / 2 ≤ η * d / 2}

theorem measurableSet_realFoldedLikelihoodEvent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    MeasurableSet (realFoldedLikelihoodEvent A η) := by
  have hS : Measurable (fun p : (Fin d → ℝ) × (Fin d → Fin 2) =>
      fun i => realSignValue (p.2 i) * p.1 i) :=
    Measurable.of_eval fun i => ((measurable_of_finite realSignValue).comp
      ((measurable_pi_apply i).comp measurable_snd)).mul ((measurable_pi_apply i).comp measurable_fst)
  have hlin : Measurable (fun x : Fin d → ℝ => A⁻¹ *ᵥ x) :=
    (Matrix.toLin' A⁻¹).continuous_of_finiteDimensional.measurable
  have he : Measurable (@realEnergy d) := by unfold realEnergy; fun_prop
  let Ω := (Fin d → ℝ) × (Fin d → Fin 2)
  let t := (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2
  have ht : MeasurableSet {p : Ω | t ≤ Real.log |A.det|} :=
    measurableSet_le (measurable_const : Measurable (fun _ : Ω => t))
      (measurable_const : Measurable (fun _ : Ω => Real.log |A.det|))
  exact ((measurableSet_realMagnitudeOrthant d).preimage measurable_fst).inter <|
    ht.inter (measurableSet_le (((he.comp measurable_fst).div_const _).sub
      ((he.comp (hlin.comp hS)).div_const _)) measurable_const)

/-- Restricted folded measure is dominated by the counting reference on the likelihood event. -/
theorem real_folded_likelihood_measure_domination {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (η : ℝ) :
    ((stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))).restrict
        (realFoldedLikelihoodEvent A η) ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η))) •
        (realHalfNormalReference d).prod Measure.count := by
  let C := ENNReal.ofReal (Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)))
  let B := realFoldedLikelihoodEvent A η
  let ν : Measure (Fin d → ℝ) := volume.restrict (realMagnitudeOrthant d)
  let φ := fun p : (Fin d → ℝ) × (Fin d → Fin 2) => ENNReal.ofReal (realFoldedDensity A p.1 p.2)
  let q := fun a : Fin d → ℝ => ENNReal.ofReal (realHalfNormalDensity a)
  have hq : Measurable q := by dsimp [q, realHalfNormalDensity, realEnergy]; fun_prop
  have hC (p : (Fin d → ℝ) × (Fin d → Fin 2)) (hp : p ∈ B) : φ p ≤ C * q p.1 := by
    let w := fun i => realSignValue (p.2 i) * p.1 i
    let x := A⁻¹ *ᵥ w
    have hx : A *ᵥ x = w := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
    have hpEq : realMagnitudeSign (A *ᵥ x) = p := by
      rw [hx]
      exact realMagnitudeSign_signed_input p.1 p.2 hp.1
    have henergy : realEnergy (A *ᵥ x) = realEnergy p.1 := by
      rw [hx]
      unfold realEnergy
      apply Finset.sum_congr rfl
      intro i _
      rw [← sq_abs (w i), abs_mul_realSignValue _ (hp.1 i).le]
    have H := real_folded_density_domination hd A hA x η hp.2.1
      (by simpa only [henergy] using hp.2.2)
    dsimp only at H
    rw [hpEq] at H
    exact (ENNReal.ofReal_le_ofReal H).trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le)
  rw [stdRealGaussianVec_map_folded_density A hA, restrict_withDensity (measurableSet_realFoldedLikelihoodEvent A η),
    ← withDensity_indicator (measurableSet_realFoldedLikelihoodEvent A η)]
  change (ν.prod Measure.count).withDensity (B.indicator φ) ≤ C • (ν.withDensity q).prod Measure.count
  rw [prod_withDensity_left hq]
  change _ ≤ C • (ν.prod Measure.count).withDensity (q ∘ Prod.fst)
  rw [← withDensity_smul C (hq.comp measurable_fst)]
  apply withDensity_mono
  exact ae_of_all _ fun p => by
    by_cases hp : p ∈ B
    · simpa only [Set.indicator_of_mem hp, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using hC p hp
    · simp only [Set.indicator_of_notMem hp, zero_le]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
