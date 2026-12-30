import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalAuxiliary
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PredictionContraction
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SeededModes

/-! The conditional-mean tower for the actual sum of the two randomized encoder inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def sourceFromModes {n : ℕ} (i : Fin 2) (A B : MacBlock n) : MacBlock n :=
  (Real.sqrt 2)⁻¹ • (if i = 0 then A + B else A - B)

theorem macSource_eq_from_modes {n : ℕ} (ρ : ℝ) (i : Fin 2) (z : MacLatents n) :
    macSource ρ i z = sourceFromModes i (macSumMode ρ z) (macDifferenceMode ρ z) := by
  let k := (Real.sqrt (2 : ℝ))⁻¹
  have hk : k * k = 1 / 2 := by
    rw [← pow_two]
    dsimp only [k]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases i
  · change macSource ρ 0 z = k •
        (k • (macSource ρ 0 z + macSource ρ 1 z) + k • (macSource ρ 0 z - macSource ρ 1 z))
    rw [← smul_add, smul_smul, hk]
    module
  · change macSource ρ 1 z = k •
        (k • (macSource ρ 0 z + macSource ρ 1 z) - k • (macSource ρ 0 z - macSource ρ 1 z))
    rw [← smul_sub, smul_smul, hk]
    module

/-- The sum of the actual encoder inputs has the conditional-mean tower used to
transfer maximal correlation from the common mode to the source sum. -/
theorem macRandomized_signal_prediction_tower {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (k : Fin n)
    (hInput : Integrable (fun z => (code.input ρ 0 z + code.input ρ 1 z) k)
      (macRandomizedLaw n seedLaw)) :
    let μ := macRandomizedLaw n seedLaw
    let A : MacLatents n × MacSeeds R → MacBlock n := fun z => macSumMode ρ z.1
    let W : MacLatents n × MacSeeds R → MacBlock n := fun z => z.1 0
    let L := fun z => (code.input ρ 0 z + code.input ρ 1 z) k
    μ[L | MeasurableSpace.comap W inferInstance] =ᵐ[μ]
      μ[μ[L | MeasurableSpace.comap A inferInstance] | MeasurableSpace.comap W inferInstance] := by
  intro μ A W L
  let V : MacLatents n × MacSeeds R → MacBlock n × MacSeeds R :=
    fun z => (macDifferenceMode ρ z.1, z.2)
  have hA : Measurable A := (macSumMode_measurable ρ).comp measurable_fst
  have hW : Measurable W := (measurable_pi_apply 0).comp measurable_fst
  have hV : Measurable V :=
    ((macDifferenceMode_measurable ρ).comp measurable_fst).prodMk measurable_snd
  let E (i : Fin 2) (x : MacBlock n × (MacBlock n × MacSeeds R)) :=
    code.encode i (sourceFromModes i x.1 x.2.1, x.2.2 i)
  let F : MacBlock n × (MacBlock n × MacSeeds R) → ℝ := fun x => (E 0 x + E 1 x) k
  have hE (i : Fin 2) : Measurable (E i) := by
    apply (code.measurable_encode i).comp
    apply Measurable.prodMk
    · let π₁ : MacBlock n × (MacBlock n × MacSeeds R) → MacBlock n := Prod.fst
      let π₂ : MacBlock n × (MacBlock n × MacSeeds R) → MacBlock n := Prod.fst ∘ Prod.snd
      have hπ₁ : Measurable π₁ := measurable_fst
      have hπ₂ : Measurable π₂ := measurable_fst.comp measurable_snd
      by_cases hi : i = 0
      · simp only [sourceFromModes, if_pos hi]
        change Measurable (((Real.sqrt (2 : ℝ))⁻¹) • (π₁ + π₂))
        exact (hπ₁.add hπ₂).const_smul _
      · simp only [sourceFromModes, if_neg hi]
        change Measurable (((Real.sqrt (2 : ℝ))⁻¹) • (π₁ - π₂))
        exact (hπ₁.sub hπ₂).const_smul _
    · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hF : Measurable F := by
    let ev := (measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
    exact ev.comp ((hE 0).add (hE 1))
  have hFactor : (fun z => F (A z, V z)) = L := by
    funext z
    simp only [F, E, A, V, L, ← macSource_eq_from_modes, RandomizedGaussianMacCode.input]
  apply condExp_factor_through hA hW
  have hInt : Integrable (fun z => F (A z, V z)) μ := by rw [hFactor]; exact hInput
  have hRemove := condExp_remove_independent_auxiliary hA hW hV
    (macRandomized_difference_seeds_independent seedLaw ρ) hF hInt
  simpa only [hFactor] using hRemove

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
