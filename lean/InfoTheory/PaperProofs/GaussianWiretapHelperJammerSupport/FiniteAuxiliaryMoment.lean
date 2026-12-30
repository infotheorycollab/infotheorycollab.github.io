import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.LikelihoodMoment
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.MemorylessLaw
import Lean.Util.CollectAxioms

/-! Positive information-density moments of a finite auxiliary, even with a noiseless observation. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

private theorem finite_label_product_domination {A Y : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    (ρ : Measure (A × Y)) [IsProbabilityMeasure ρ] (labels : Finset A)
    (hSupport : ρ.fst (↑labels : Set A)ᶜ = 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ρ ≤ c • (ρ.fst.prod ρ.snd) := by
  classical
  let invMass (a : A) : ℝ≥0∞ := if ρ.fst {a} = 0 then 0 else (ρ.fst {a})⁻¹
  let c : ℝ≥0∞ := 1 + ∑ a ∈ labels, invMass a
  have hcTop : c ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨by simp, ENNReal.sum_ne_top.mpr fun a _ => ?_⟩
    dsimp [invMass]
    split_ifs with ha
    · simp
    · exact ENNReal.inv_ne_top.mpr ha
  refine ⟨c, by simp [c], hcTop, Measure.le_iff.mpr fun S hS => ?_⟩
  let side (a : A) : Set Y := Prod.mk a ⁻¹' S
  let fiber (a : A) : Set (A × Y) := {a} ×ˢ side a
  let T : Set (A × Y) := Prod.fst ⁻¹' (↑labels : Set A)
  have hNull : ρ Tᶜ = 0 := by
    rw [Measure.fst_apply labels.finite_toSet.measurableSet.compl] at hSupport
    exact hSupport
  have hSplit : S ∩ T = ⋃ a ∈ labels, fiber a := by
    ext p
    rcases p with ⟨a, y⟩
    simp only [T, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_iUnion,
      fiber, Set.mem_prod, Set.mem_singleton_iff, side]
    refine ⟨fun ⟨h, ha⟩ => ⟨a, ha, rfl, h⟩, ?_⟩
    rintro ⟨b, hb, rfl, h⟩
    exact ⟨h, hb⟩
  have hFiber (a : A) (haLabel : a ∈ labels) : ρ (fiber a) ≤ c * (ρ.snd (side a) * ρ.fst {a}) := by
    by_cases ha : ρ.fst {a} = 0
    · have hc : ρ (fiber a) ≤ ρ.fst {a} := by
        rw [Measure.fst_apply (measurableSet_singleton a)]
        exact measure_mono (fun _ hp => hp.1)
      simpa [ha] using hc
    · have hOut : ρ (fiber a) ≤ ρ.snd (side a) := by
        rw [Measure.snd_apply (measurable_prodMk_left hS)]
        exact measure_mono (fun _ hp => hp.2)
      have hAtom : (ρ.fst {a})⁻¹ ≤ c := by
        have h := Finset.single_le_sum (f := invMass) (fun _ _ => zero_le)
          haLabel
        exact (show (ρ.fst {a})⁻¹ ≤ ∑ j ∈ labels, invMass j by simpa [invMass, ha] using h).trans
          (le_add_left le_rfl)
      calc
        _ ≤ ρ.snd (side a) := hOut
        _ = (ρ.fst {a})⁻¹ * (ρ.snd (side a) * ρ.fst {a}) := by
          rw [mul_comm (ρ.snd (side a)), ← mul_assoc,
            ENNReal.inv_mul_cancel ha (measure_ne_top _ _), one_mul]
        _ ≤ _ := by gcongr
  have hSum : ρ S ≤ ∑ a ∈ labels, ρ (fiber a) := by
    rw [← measure_inter_conull hNull (s := S), hSplit]
    exact measure_biUnion_finset_le labels fiber
  have hIntegral : (∫⁻ a, ρ.snd (side a) ∂ρ.fst) =
      ∑ a ∈ labels, ρ.snd (side a) * ρ.fst {a} := by
    have hMem : ∀ᵐ a ∂ρ.fst, a ∈ labels := by
      rw [ae_iff]
      change ρ.fst (↑labels : Set A)ᶜ = 0
      exact hSupport
    calc
      _ = ∫⁻ a in (↑labels : Set A), ρ.snd (side a) ∂ρ.fst := by
        rw [Measure.restrict_eq_self_of_ae_mem hMem]
      _ = _ := lintegral_finset _ _
  rw [smul_apply, Measure.prod_apply hS, smul_eq_mul]
  change ρ S ≤ c * ∫⁻ a, ρ.snd (side a) ∂ρ.fst
  rw [hIntegral, Finset.mul_sum]
  exact hSum.trans (Finset.sum_le_sum fun a ha => hFiber a ha)

private theorem positive_moment_of_bounded_density {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hcZero : c ≠ 0) (hcTop : c ≠ ∞) (hDom : μ ≤ c • ν) :
    Integrable (fun x => Real.exp (llr μ ν x)) μ := by
  have hAC : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hDom
  have hScaled : c⁻¹ • μ ≤ ν := by
    apply Measure.le_iff'.mpr
    intro S
    have h : c⁻¹ * μ S ≤ c⁻¹ * (c * ν S) := by
      have hS := Measure.le_iff'.mp hDom S
      rw [smul_apply, smul_eq_mul] at hS
      gcongr
    simpa only [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hcZero hcTop, one_mul]
      using h
  have hDerivative := Measure.rnDeriv_le_one_of_le hScaled
  have hScaledDerivative := Measure.rnDeriv_smul_left_of_ne_top μ ν
    (show c⁻¹ ≠ ∞ from ENNReal.inv_ne_top.mpr hcZero)
  have hBound : ∀ᵐ p ∂ν, μ.rnDeriv ν p ≤ c := by
    filter_upwards [hDerivative, hScaledDerivative] with p hp hp'
    rw [hp'] at hp
    change c⁻¹ * μ.rnDeriv ν p ≤ 1 at hp
    have h : c * (c⁻¹ * μ.rnDeriv ν p) ≤ c * 1 := mul_le_mul' le_rfl hp
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hcZero hcTop, one_mul, mul_one] at h
  refine (integrable_const c.toReal).mono' (measurable_llr μ ν).exp.aestronglyMeasurable ?_
  filter_upwards [hAC hBound, exp_llr_of_ac μ ν hAC] with p hp hExp
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), hExp]
  exact ENNReal.toReal_mono hcTop hp

/-- A finite auxiliary has a finite positive likelihood moment at exponent one,
without a restriction on the observation space or on Gaussian noise variance. -/
theorem finite_auxiliary_information_moment {A Y : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    (ρ : Measure (A × Y)) [IsProbabilityMeasure ρ] (labels : Finset A)
    (hSupport : ρ.fst (↑labels : Set A)ᶜ = 0) :
    let μ := ρ.fst.prod ρ.snd
    (∃ t > 0, Integrable (fun x => Real.exp (t * llr ρ μ x)) ρ) ∧
      klDiv ρ μ ≠ ∞ ∧
      HasDerivWithinAt (fun t => Real.log (∫ x, Real.exp (t * llr ρ μ x) ∂ρ))
        (klDiv ρ μ).toReal (Set.Ici 0) 0 := by
  intro μ
  obtain ⟨c, hcZero, hcTop, hDom⟩ := finite_label_product_domination ρ labels hSupport
  have hMoment : ∃ t > 0, Integrable (fun x => Real.exp (t * llr ρ μ x)) ρ := by
    refine ⟨1, zero_lt_one, ?_⟩
    simpa only [one_mul] using positive_moment_of_bounded_density ρ μ hcZero hcTop hDom
  exact ⟨hMoment, information_logMoment_derivative (Measure.absolutelyContinuous_of_le_smul hDom) hMoment⟩

/-- The finite-alphabet case of the moment claim in Lemma 2(1) on the actual channel. -/
theorem MemorylessLaw.exponentialMomentOK_of_finite_support (law : MemorylessLaw)
    [MeasurableSingletonClass law.Aux] (τ : ℝ) (labels : Finset law.Aux)
    (hSupport : law.aux (↑labels : Set law.Aux)ᶜ = 0) : law.ExponentialMomentOK τ := by
  refine finite_auxiliary_information_moment (law.observationJoint 1 τ) labels ?_
  rw [MemorylessLaw.observationJoint, Measure.fst_compProd]
  exact hSupport

/-- The finite-alphabet special case uses every element of the auxiliary space. -/
theorem MemorylessLaw.exponentialMomentOK_of_finite (law : MemorylessLaw)
    [Fintype law.Aux] [MeasurableSingletonClass law.Aux] (τ : ℝ) : law.ExponentialMomentOK τ :=
  law.exponentialMomentOK_of_finite_support τ Finset.univ (by simp)

open Lean in
run_cmd do
  for decl in [``finite_auxiliary_information_moment, ``MemorylessLaw.exponentialMomentOK_of_finite_support,
      ``MemorylessLaw.exponentialMomentOK_of_finite] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
