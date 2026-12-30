import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith

/-! Mutual information for the standard Borel variables used in the relay converse. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

universe u v

/-- Mutual information in nats, defined on general measurable sample spaces. -/
def mutualInformation {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (x : Ω → X) (y : Ω → Y) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map (fun ω ↦ (x ω, y ω))) ((μ.map x).prod (μ.map y))

/-- Conditional mutual information in nats via regular conditional laws. -/
def conditionalMutualInformation {Ω X Y V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : Ω → X) (y : Ω → Y) (v : Ω → V) : ℝ≥0∞ :=
  ∫⁻ z : V, InformationTheory.klDiv (condDistrib (fun ω ↦ (x ω, y ω)) v μ z)
    ((condDistrib x v μ z).prod (condDistrib y v μ z)) ∂(μ.map v)

/-- The inequality in Proposition 2, written additively to include infinite conditional information. -/
def ForwardedNoiseInequality : Prop :=
  ∀ {Ω : Type u} {V : Type v} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) (_ : 1 < a) (x zr z : Ω → ℝ) (v : Ω → V),
    Measurable x → Measurable zr → Measurable z → Measurable v →
    Integrable (fun ω ↦ (x ω) ^ 2) μ →
    μ.map zr = gaussianReal 0 1 → IndepFun zr x μ →
    μ.map z = gaussianReal 0 1 → IndepFun z (fun ω ↦ (x ω, zr ω, v ω)) μ →
    ENNReal.ofReal (a ^ 2 - 1) * conditionalMutualInformation μ x (fun ω ↦ x ω + z ω) v ≤
      ENNReal.ofReal (a ^ 2 - 1) * conditionalMutualInformation μ x (fun ω ↦ a * x ω + zr ω) v +
        conditionalMutualInformation μ v zr x

/-- The forwarded-noise inequality implies a nonpositive surplus at every admissible weight. -/
theorem forwarded_noise_weighted_of_extremal {a μ : ℝ} {I₁ I₂ I₃ : ℝ≥0∞}
    (ha : 1 < a) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2))
    (hInfo : ENNReal.ofReal (a ^ 2 - 1) * I₁ ≤ ENNReal.ofReal (a ^ 2 - 1) * I₂ + I₃) :
    ENNReal.ofReal μ * I₁ ≤ ENNReal.ofReal μ * I₂ + ENNReal.ofReal (1 - μ) * I₃ := by
  let A := a ^ 2
  let q := μ / (A - 1)
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hA₁ : 0 < A - 1 := sub_pos.mpr hA
  have hq : 0 ≤ q := div_nonneg hμ.1 hA₁.le
  have hμA : μ * A ≤ A - 1 := by
    have hμ' : μ ≤ (A - 1) / A := by
      rw [sub_div, div_self hA₀.ne']
      exact hμ.2
    exact (le_div_iff₀ hA₀).mp hμ'
  have hq₁ : q ≤ 1 - μ := (div_le_iff₀ hA₁).mpr (by nlinarith only [hμA])
  have hProd : ENNReal.ofReal q * ENNReal.ofReal (A - 1) = ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_mul hq]
    dsimp only [q]
    rw [div_mul_cancel₀ _ hA₁.ne']
  change ENNReal.ofReal (A - 1) * I₁ ≤ ENNReal.ofReal (A - 1) * I₂ + I₃ at hInfo
  calc
    _ = ENNReal.ofReal q * (ENNReal.ofReal (A - 1) * I₁) := by rw [← mul_assoc, hProd]
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (A - 1) * I₂ + I₃) :=
      mul_le_mul_right hInfo _
    _ = ENNReal.ofReal μ * I₂ + ENNReal.ofReal q * I₃ := by rw [mul_add, ← mul_assoc, hProd]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hq₁) I₃)

/-- Cancelling the finite relay-noise penalty gives the two-term weighted bound. -/
theorem weighted_bound_of_nletter_and_extremal {a μ : ℝ}
    {rate mac relay destination conditionedRelay noise : ℝ≥0∞}
    (ha : 1 < a) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2))
    (hRelayFinite : conditionedRelay ≠ ⊤) (hNoiseFinite : noise ≠ ⊤)
    (hNLetter : rate + ENNReal.ofReal μ * conditionedRelay + ENNReal.ofReal (1 - μ) * noise ≤
      ENNReal.ofReal (1 - μ) * mac + ENNReal.ofReal μ * relay + ENNReal.ofReal μ * destination)
    (hExtremal : ENNReal.ofReal (a ^ 2 - 1) * destination ≤
      ENNReal.ofReal (a ^ 2 - 1) * conditionedRelay + noise) :
    rate ≤ ENNReal.ofReal (1 - μ) * mac + ENNReal.ofReal μ * relay := by
  let penalty := ENNReal.ofReal μ * conditionedRelay + ENNReal.ofReal (1 - μ) * noise
  have hPenalty : penalty ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRelayFinite,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNoiseFinite⟩
  refine ENNReal.le_of_add_le_add_right hPenalty ?_
  have h₁ : rate + penalty ≤ ENNReal.ofReal (1 - μ) * mac + ENNReal.ofReal μ * relay +
        ENNReal.ofReal μ * destination := by
    simpa only [penalty, add_assoc] using hNLetter
  exact h₁.trans (add_le_add le_rfl (forwarded_noise_weighted_of_extremal ha hμ hExtremal))

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
