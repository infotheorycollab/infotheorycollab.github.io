import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SeededModes

/-! Independence of the entire encoder signal and source from channel noise. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

namespace RandomizedGaussianMacCode

variable {n : ℕ} {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]

def signal (code : RandomizedGaussianMacCode n R) (ρ : ℝ) (z : MacLatents n × MacSeeds R) :
    MacBlock n := code.input ρ 0 z + code.input ρ 1 z

theorem signal_measurable (code : RandomizedGaussianMacCode n R) (ρ : ℝ) :
    Measurable (code.signal ρ) :=
  (code.measurable_input ρ 0).add (code.measurable_input ρ 1)

end RandomizedGaussianMacCode

private def restoreZeroNoise {n : ℕ} {R : Fin 2 → Type*}
    (z : (Fin 3 → MacBlock n) × MacSeeds R) : MacLatents n × MacSeeds R :=
  (Fin.snoc z.1 0, z.2)

private theorem restoreZeroNoise_measurable {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] : Measurable (restoreZeroNoise (n := n) (R := R)) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using
      (measurable_const : Measurable (fun _ : (Fin 3 → MacBlock n) × MacSeeds R => (0 : MacBlock n)))
  | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst

private theorem source_restoreZeroNoise {n : ℕ} {R : Fin 2 → Type*} (ρ : ℝ) (i : Fin 2)
    (z : MacLatents n × MacSeeds R) :
    macSource ρ i (restoreZeroNoise (macLatentRest 3 z.1, z.2)).1 = macSource ρ i z.1 := by
  fin_cases i <;> rfl

theorem macRandomized_signal_modes_independent_noise {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R) (ρ : ℝ) :
    IndepFun (fun z : MacLatents n × MacSeeds R =>
      (macSumMode ρ z.1, macDifferenceMode ρ z.1, code.signal ρ z))
      (fun z => z.1 3) (macRandomizedLaw n seedLaw) := by
  let F : MacLatents n × MacSeeds R → MacBlock n × MacBlock n × MacBlock n :=
    fun z => (macSumMode ρ z.1, macDifferenceMode ρ z.1, code.signal ρ z)
  have hF : Measurable F :=
    ((macSumMode_measurable ρ).comp measurable_fst).prodMk
      (((macDifferenceMode_measurable ρ).comp measurable_fst).prodMk (code.signal_measurable ρ))
  have h := (macRandomized_coordinate_independent_rest (n := n) seedLaw 3).symm.comp
    (hF.comp restoreZeroNoise_measurable) measurable_id
  have hSame : (fun z : MacLatents n × MacSeeds R =>
      F (restoreZeroNoise (macLatentRest 3 z.1, z.2))) = F := by
    funext z
    simp only [F, macSumMode, macDifferenceMode, RandomizedGaussianMacCode.signal,
      RandomizedGaussianMacCode.input, source_restoreZeroNoise]
    rfl
  change IndepFun F (fun z => z.1 3) (macRandomizedLaw n seedLaw)
  simpa only [Function.comp_def, hSame, id_eq] using h

theorem macRandomized_noise_coordinates_law {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] :
    (macRandomizedLaw n seedLaw).map (fun z : MacLatents n × MacSeeds R => (z.1 3).ofLp) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  let h := (macLatentCoordinate_preserving n 3).comp (macRandomizedLaw_fst_preserving n seedLaw)
  change (macRandomizedLaw n seedLaw).map (ofLp ∘ ((fun w : MacLatents n => w 3) ∘ Prod.fst)) = _
  rw [← Measure.map_map (WithLp.measurable_ofLp 2 (Fin n → ℝ)) h.measurable, h.map_eq,
    ← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 (Fin n → ℝ))
      (WithLp.measurable_toLp 2 (Fin n → ℝ))]
  rw [show (ofLp ∘ toLp 2 : (Fin n → ℝ) → Fin n → ℝ) = id from rfl, Measure.map_id]

theorem standard_gaussian_second_moment : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hVar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  change variance (id : ℝ → ℝ) (gaussianReal 0 1) = 1 at hVar
  rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))] at hVar
  simpa only [id_eq, Pi.pow_apply, integral_id_gaussianReal, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero, NNReal.coe_one] using hVar

theorem macRandomized_noise_coordinate_preserving {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (k : Fin n) :
    MeasurePreserving (fun z : MacLatents n × MacSeeds R => z.1 3 k)
      (macRandomizedLaw n seedLaw) (gaussianReal 0 1) := by
  have hNoise : MeasurePreserving (fun z : MacLatents n × MacSeeds R => (z.1 3).ofLp)
      (macRandomizedLaw n seedLaw) (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    ⟨(WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      ((measurable_pi_apply 3).comp measurable_fst), macRandomized_noise_coordinates_law seedLaw⟩
  exact (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) k).comp hNoise

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
