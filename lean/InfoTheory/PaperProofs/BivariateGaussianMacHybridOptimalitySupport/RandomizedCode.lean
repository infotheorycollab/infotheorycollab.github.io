import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel

/-! Random encoders with independent private seeds and measurable reconstructors. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

abbrev MacSeeds (R : Fin 2 → Type*) := ∀ i, R i

def macRandomizedLaw (n : ℕ) {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]
    (seedLaw : ∀ i, Measure (R i)) : Measure (MacLatents n × MacSeeds R) :=
  (macLatentLaw n).prod (Measure.pi seedLaw)

instance (n : ℕ) {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]
    (seedLaw : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (seedLaw i)] :
    IsProbabilityMeasure (macRandomizedLaw n seedLaw) := by
  unfold macRandomizedLaw
  infer_instance

theorem macRandomizedLaw_fst_preserving (n : ℕ) {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] :
    MeasurePreserving Prod.fst (macRandomizedLaw n seedLaw) (macLatentLaw n) :=
  measurePreserving_fst

structure RandomizedGaussianMacCode (n : ℕ) (R : Fin 2 → Type*)
    [∀ i, MeasurableSpace (R i)] where
  encode : ∀ i, MacBlock n × R i → MacBlock n
  decode : Fin 2 → MacBlock n → MacBlock n
  measurable_encode : ∀ i, Measurable (encode i)
  measurable_decode : ∀ i, Measurable (decode i)

namespace RandomizedGaussianMacCode

variable {n : ℕ} {R : Fin 2 → Type*} [∀ i, MeasurableSpace (R i)]

def input (code : RandomizedGaussianMacCode n R) (ρ : ℝ) (i : Fin 2)
    (x : MacLatents n × MacSeeds R) : MacBlock n :=
  code.encode i (macSource ρ i x.1, x.2 i)

theorem measurable_input (code : RandomizedGaussianMacCode n R) (ρ : ℝ) (i : Fin 2) :
    Measurable (code.input ρ i) :=
  (code.measurable_encode i).comp
    (((macSource_measurable ρ i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

def output (code : RandomizedGaussianMacCode n R) (ρ : ℝ)
    (x : MacLatents n × MacSeeds R) : MacBlock n :=
  code.input ρ 0 x + code.input ρ 1 x + x.1 3

theorem measurable_output (code : RandomizedGaussianMacCode n R) (ρ : ℝ) :
    Measurable (code.output ρ) :=
  ((code.measurable_input ρ 0).add (code.measurable_input ρ 1)).add
    ((measurable_pi_apply 3).comp measurable_fst)

def power (code : RandomizedGaussianMacCode n R) (seedLaw : ∀ i, Measure (R i))
    (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖code.input ρ i x‖ ^ 2) ∂macRandomizedLaw n seedLaw) / (n : ℝ≥0∞)

def distortion (code : RandomizedGaussianMacCode n R) (seedLaw : ∀ i, Measure (R i))
    (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖macSource ρ i x.1 - code.decode i (code.output ρ x)‖ ^ 2)
    ∂macRandomizedLaw n seedLaw) / (n : ℝ≥0∞)

theorem input_memLp_of_finite_power (code : RandomizedGaussianMacCode n R)
    (seedLaw : ∀ i, Measure (R i)) (ρ : ℝ) (i : Fin 2)
    (hPower : code.power seedLaw ρ i < ∞) :
    MemLp (code.input ρ i) 2 (macRandomizedLaw n seedLaw) := by
  have hMeasure : AEStronglyMeasurable (code.input ρ i) (macRandomizedLaw n seedLaw) :=
    (code.measurable_input ρ i).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hMeasure).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((code.measurable_input ρ i).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
  intro hInfinite
  have hCast : (n : ℝ≥0∞) ≠ ∞ := by simp
  rw [power, hInfinite, ENNReal.top_div_of_ne_top hCast] at hPower
  exact (lt_irrefl _ hPower)

/-- A deterministic code as a randomized code whose encoders ignore the local seeds. -/
def ofDeterministic (code : GaussianMacCode n) : RandomizedGaussianMacCode n R where
  encode i x := code.encode i x.1
  decode := code.decode
  measurable_encode i := (code.measurable_encode i).comp measurable_fst
  measurable_decode := code.measurable_decode

variable (seedLaw : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (seedLaw i)]

theorem ofDeterministic_power (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) :
    (ofDeterministic (R := R) code).power seedLaw ρ i = code.power ρ i := by
  unfold power GaussianMacCode.power
  congr 1
  exact (macRandomizedLaw_fst_preserving n seedLaw).lintegral_comp
    ((code.measurable_input ρ i).norm.pow_const 2).ennreal_ofReal

theorem ofDeterministic_distortion (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) :
    (ofDeterministic (R := R) code).distortion seedLaw ρ i = code.distortion ρ i := by
  unfold distortion GaussianMacCode.distortion
  congr 1
  exact (macRandomizedLaw_fst_preserving n seedLaw).lintegral_comp
    (((macSource_measurable ρ i).sub ((code.measurable_decode i).comp
      (code.measurable_output ρ))).norm.pow_const 2).ennreal_ofReal

end RandomizedGaussianMacCode
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
