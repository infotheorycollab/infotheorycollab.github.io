import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSideInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.AdditivePredictionEnergy
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockEnergyCoordinates
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.NoiseSeparation

/-! Actual Gaussian MAC output information bounds, with and without the sum mode. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open GaussianRelayFinitePowerCapacity (mutualInformation)
open MimoIcConstantDof (vectorGaussian)

theorem macRandomized_output_information_bounds {n : ℕ} (hn : 0 < n)
    {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    {ρ p : ℝ} (hBudget : ∀ i, code.power seedLaw ρ i ≤ ENNReal.ofReal p) :
    let μ := macRandomizedLaw n seedLaw
    let A : MacLatents n × MacSeeds R → MacBlock n := fun z => macSumMode ρ z.1
    let B : MacLatents n × MacSeeds R → MacBlock n := fun z => macDifferenceMode ρ z.1
    let Y := code.output ρ
    let H := (∑ k, ∫ z, Y z k ^ 2 ∂μ) / (n : ℝ)
    let J := (∑ k, ∫ z, (Y z k - μ[fun z => Y z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) / (n : ℝ)
    mutualInformation μ Y (fun z i => ![A z, B z] i) ≤ ENNReal.ofReal ((n : ℝ) / 2 * Real.log H) ∧
    mutualInformation μ Y B ≤ ENNReal.ofReal ((n : ℝ) / 2 * Real.log J) := by
  intro μ A B Y
  dsimp only
  let H := (∑ k, ∫ z, Y z k ^ 2 ∂μ) / (n : ℝ)
  let J := (∑ k, ∫ z, (Y z k - μ[fun z => Y z k |
    MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) / (n : ℝ)
  change mutualInformation μ Y (fun z i => ![A z, B z] i) ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log H) ∧
    mutualInformation μ Y B ≤ ENNReal.ofReal ((n : ℝ) / 2 * Real.log J)
  let Ω := MacLatents n × MacSeeds R
  let L := code.signal ρ
  let X : Ω → MacBlock n × (MacBlock n × MacBlock n) := fun z => (A z, B z, L z)
  let Z : Ω → Fin n → ℝ := fun z => (z.1 3).ofLp
  let f : MacBlock n × (MacBlock n × MacBlock n) → Fin n → ℝ := fun x => x.2.2.ofLp
  let castOut : (Fin n → ℝ) → MacBlock n := toLp 2
  have hOf : Measurable (WithLp.ofLp : MacBlock n → Fin n → ℝ) :=
    WithLp.measurable_ofLp 2 (Fin n → ℝ)
  have hCastOut : Measurable castOut := WithLp.measurable_toLp 2 (Fin n → ℝ)
  have hA : Measurable A := (macSumMode_measurable ρ).comp measurable_fst
  have hB : Measurable B := (macDifferenceMode_measurable ρ).comp measurable_fst
  have hY : Measurable Y := code.measurable_output ρ
  have hX : Measurable X := hA.prodMk (hB.prodMk (code.signal_measurable ρ))
  have hZ : Measurable Z := hOf.comp ((measurable_pi_apply 3).comp measurable_fst)
  have hf : Measurable f := hOf.comp (measurable_snd.comp measurable_snd)
  have hInd := macRandomized_signal_modes_independent_noise seedLaw code ρ
  have hIndZ : IndepFun X Z μ := hInd.comp measurable_id hOf
  have hNoise : μ.map Z = vectorGaussian 0 1 := macRandomized_noise_coordinates_law seedLaw
  have hAB : IndepFun A B μ :=
    (macRandomized_difference_seeds_independent (n := n) seedLaw ρ).comp
      measurable_fst measurable_fst
  have hInput (i : Fin 2) : MemLp (code.input ρ i) 2 μ :=
    code.input_memLp_of_finite_power seedLaw ρ i ((hBudget i).trans_lt ENNReal.ofReal_lt_top)
  have hL : MemLp L 2 μ := (hInput 0).add (hInput 1)
  have hMom : Integrable (fun z => ∑ k, f (X z) k ^ 2) μ :=
    integrable_finsetSum _ fun k _ => (macBlock_memLp_coordinate hL k).integrable_sq
  have hNoiseMoment (k : Fin n) :
      MemLp (fun z => Z z k) 2 μ ∧ (∫ z, Z z k ∂μ) = 0 ∧ (∫ z, Z z k ^ 2 ∂μ) = 1 := by
    have h := macRandomized_noise_coordinate_preserving seedLaw k
    have hLp := (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving h
    have hZero : ∫ z, Z z k ∂μ = 0 := by
      calc
        (∫ z, Z z k ∂μ) = ∫ x : ℝ, id x ∂(gaussianReal 0 1) := by
          rw [← h.map_eq]
          exact (integral_map h.aemeasurable measurable_id.aestronglyMeasurable).symm
        _ = 0 := integral_id_gaussianReal
    have hOne : ∫ z, Z z k ^ 2 ∂μ = 1 := by
      have hSq : Measurable (fun z : ℝ => z ^ 2) := measurable_id.pow_const 2
      rw [← integral_map h.aemeasurable hSq.aestronglyMeasurable, h.map_eq]
      exact standard_gaussian_second_moment
    exact ⟨hLp, hZero, hOne⟩
  have hCoordMeas (k : Fin n) : Measurable (fun x : MacBlock n => x k) :=
    (measurable_pi_apply k).comp hOf
  have hNoisePair (k : Fin n) : IndepFun (fun z => (A z, L z k)) (fun z => Z z k) μ :=
    hInd.comp (measurable_fst.prodMk ((hCoordMeas k).comp
      (measurable_snd.comp measurable_snd))) (hCoordMeas k)
  have hEnergy (k : Fin n) :
      (∫ z, Y z k ^ 2 ∂μ) = (∫ z, L z k ^ 2 ∂μ) + 1 ∧
      (∫ z, (Y z k - μ[fun z => Y z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) =
        (∫ z, (L z k - μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) + 1 := by
    obtain ⟨hZLp, hZero, hOne⟩ := hNoiseMoment k
    have h := integral_additive_predictionEnergy hA ((measurable_pi_apply k).comp hZ)
      (macBlock_memLp_coordinate hL k) hZLp (hNoisePair k) hZero
    change (∫ z, Y z k ^ 2 ∂μ) = (∫ z, L z k ^ 2 ∂μ) + (∫ z, Z z k ^ 2 ∂μ) ∧
      (∫ z, (Y z k - μ[fun z => Y z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) =
        (∫ z, Y z k ^ 2 ∂μ) - (∫ z, μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z ^ 2 ∂μ) at h
    rw [hOne] at h
    refine ⟨h.1, ?_⟩
    have hLparts := integral_predictionEnergy hA.comap_le (macBlock_memLp_coordinate hL k)
    linarith [h.1, h.2]
  have hHEq : 1 + (∫ z, ∑ k, f (X z) k ^ 2 ∂μ) / (n : ℝ) = H := by
    dsimp only [H]
    rw [integral_finsetSum _ (fun k _ => (macBlock_memLp_coordinate hL k).integrable_sq)]
    simp_rw [fun k => (hEnergy k).1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    <;> ring
  let Out := fun z => f (X z) + Z z
  let Modes : MacBlock n × (MacBlock n × MacBlock n) → Fin 2 → MacBlock n :=
    fun x => ![x.1, x.2.1]
  have hModes : Measurable Modes := Measurable.of_eval fun i => by
    fin_cases i
    exacts [measurable_fst, measurable_fst.comp measurable_snd]
  have hOut : Measurable Out := (hf.comp hX).add hZ
  have hTotal := (mutualInformation_comp_le μ hOut hX hCastOut hModes).trans
    ((mutualInformation_comm μ hX hOut).le.trans
      (block_information_le_gaussian_second_moment hn μ X Z f hX hZ hf hIndZ hNoise hMom))
  change mutualInformation μ Y (fun z i => ![A z, B z] i) ≤ _ at hTotal
  rw [hHEq] at hTotal
  refine ⟨hTotal, ?_⟩
  have hPredMeas : StronglyMeasurable[MeasurableSpace.comap A inferInstance] (μ[L | MeasurableSpace.comap A inferInstance]) := stronglyMeasurable_condExp
  obtain ⟨g, hg, hgEq⟩ := hPredMeas.exists_eq_measurable_comp
  let f' : MacBlock n × (MacBlock n × MacBlock n) → Fin n → ℝ :=
    fun x => f x - (g x.1).ofLp
  have hf' : Measurable f' := hf.sub (hOf.comp (hg.measurable.comp measurable_fst))
  have hComp (k : Fin n) :
      (fun z => f' (X z) k) =ᵐ[μ] fun z => L z k - μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z := by
    let π : MacBlock n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) k
    have hπ := π.comp_condExp_comm (m := MeasurableSpace.comap A inferInstance) (hL.integrable one_le_two)
    filter_upwards [hπ] with z hz
    change μ[L | MeasurableSpace.comap A inferInstance] z k = μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z at hz
    change L z k - g (A z) k = _
    rw [← hz, hgEq]
    rfl
  have hInt (k : Fin n) : Integrable (fun z => f' (X z) k ^ 2) μ := by
    have hLp := macBlock_memLp_coordinate hL k
    have hCLp : MemLp (μ[fun z => L z k | MeasurableSpace.comap A inferInstance]) 2 μ :=
      hLp.condExp one_le_two
    apply ((hLp.sub hCLp).integrable_sq).congr
    filter_upwards [hComp k] with z hz
    change (L z k - μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z) ^ 2 =
      f' (X z) k ^ 2
    rw [hz]
  have hMom' : Integrable (fun z => ∑ k, f' (X z) k ^ 2) μ :=
    integrable_finsetSum Finset.univ fun k _ => hInt k
  have hJEq : 1 + (∫ z, ∑ k, f' (X z) k ^ 2 ∂μ) / (n : ℝ) = J := by
    have hSq (k : Fin n) :
        (∫ z, f' (X z) k ^ 2 ∂μ) = ∫ z, (L z k - μ[fun z => L z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hComp k] with z hz
      rw [hz]
    have hSums :
        (∑ k, ∫ z, (Y z k - μ[fun z => Y z k | MeasurableSpace.comap A inferInstance] z) ^ 2 ∂μ) =
          (∑ k, ∫ z, f' (X z) k ^ 2 ∂μ) + (n : ℝ) := by
      calc
        _ = ∑ k, ((∫ z, f' (X z) k ^ 2 ∂μ) + 1) :=
          Finset.sum_congr rfl fun k _ => (hEnergy k).2.trans (congrArg (· + 1) (hSq k).symm)
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp
    have hCoordinates : (∫ z, ∑ k, f' (X z) k ^ 2 ∂μ) = ∑ k, ∫ z, f' (X z) k ^ 2 ∂μ :=
      integral_finsetSum (f := fun k z => f' (X z) k ^ 2) Finset.univ (fun k _ => hInt k)
    dsimp only [J]
    rw [hCoordinates, hSums]
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    <;> ring
  let Obs : Ω → MacBlock n × (Fin n → ℝ) := fun z => (A z, f' (X z) + Z z)
  let addBack : MacBlock n × (Fin n → ℝ) → MacBlock n :=
    fun q => castOut (q.2 + (g q.1).ofLp)
  have hAddBack : Measurable addBack :=
    hCastOut.comp (measurable_snd.add (hOf.comp (hg.measurable.comp measurable_fst)))
  have hObs : Measurable Obs := hA.prodMk ((hf'.comp hX).add hZ)
  have hRecover : addBack ∘ Obs = Y := by
    funext z
    change toLp 2 (f (X z) - (g (A z)).ofLp + Z z + (g (A z)).ofLp) = Y z
    have hShift : f (X z) - (g (A z)).ofLp + Z z + (g (A z)).ofLp =
        f (X z) + Z z := by abel
    rw [hShift] <;> rfl
  have hSide := block_information_with_side_le hn μ hX hZ
    (a := Prod.fst) (b := Prod.fst ∘ Prod.snd) measurable_fst
    (measurable_fst.comp measurable_snd) hf' hIndZ hNoise hAB.symm hMom'
  change mutualInformation μ B Obs ≤ _ at hSide
  rw [hJEq] at hSide
  have hDPI := mutualInformation_comp_le μ hB hObs measurable_id hAddBack
  rw [hRecover] at hDPI
  exact (mutualInformation_comm μ hB hY).le.trans (hDPI.trans hSide)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
