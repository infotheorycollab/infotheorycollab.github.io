import Mathlib

/-!
# Causal rate-distortion: operational definitions

Entropies of countable-valued random variables take values in `ℝ≥0∞` (so an infinite entropy is
really `∞`, never a junk value), and the rate, the distortion and the causal rate-distortion function
are limits superior and infima in `ℝ≥0∞`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω 𝒳 𝒴 Ξ S : Type*}

/-- Shannon entropy in nats of a countable-valued random variable, as an extended nonnegative real. -/
noncomputable def discEntropy [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → S) : ℝ≥0∞ :=
  ∑' s, ENNReal.ofReal (Real.negMulLog (μ.real (Y ⁻¹' {s})))

/-- The first `n` samples of a process. -/
def hist (Y : ℕ → Ω → 𝒴) (n : ℕ) (ω : Ω) : Fin n → 𝒴 := fun i => Y i ω

/-- Operational rate in nats per sample: `limsup H(Y₁,…,Yₙ)/n`. -/
noncomputable def rateNats [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → 𝒴) : ℝ≥0∞ :=
  limsup (fun n : ℕ => discEntropy μ (hist Y n) / n) atTop

/-- Operational rate in bits per sample. -/
noncomputable def rateBits [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → 𝒴) : ℝ≥0∞ :=
  limsup (fun n : ℕ => discEntropy μ (hist Y n) / ENNReal.ofReal (Real.log 2) / n) atTop

/-- Average distortion: `limsup (1/n) ∑ E d(X_t, Y_t)`. -/
noncomputable def avgDist [MeasurableSpace Ω] (μ : Measure Ω) (d : 𝒳 → 𝒴 → ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ) / n) atTop

/-- A deterministic causal reproduction coder (Neuhoff–Gilbert): measurable maps of the source past
and present, each with countable range. -/
structure CausalCoder (𝒳 𝒴 : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] where
  enc : (t : ℕ) → (Fin (t + 1) → 𝒳) → 𝒴
  measurable_enc : ∀ t, Measurable (enc t)
  countable_range : ∀ t, (Set.range (enc t)).Countable

/-- Reproduction process of a deterministic causal coder. -/
def CausalCoder.out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (f : CausalCoder 𝒳 𝒴)
    (X : ℕ → Ω → 𝒳) : ℕ → Ω → 𝒴 := fun t ω => f.enc t (hist X (t + 1) ω)

/-- A randomized causal coder: the maps may also use an auxiliary variable with values in `Ξ`. -/
structure RandCausalCoder (𝒳 𝒴 Ξ : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ξ] where
  enc : (t : ℕ) → (Fin (t + 1) → 𝒳) × Ξ → 𝒴
  measurable_enc : ∀ t, Measurable (enc t)
  countable_range : ∀ t, (Set.range (enc t)).Countable

/-- Reproduction process of a randomized causal coder driven by the auxiliary variable `U`. -/
def RandCausalCoder.out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ξ]
    (f : RandCausalCoder 𝒳 𝒴 Ξ) (X : ℕ → Ω → 𝒳) (U : Ω → Ξ) : ℕ → Ω → 𝒴 :=
  fun t ω => f.enc t (hist X (t + 1) ω, U ω)

/-- A deterministic coder as a randomized one that ignores its auxiliary variable. -/
def CausalCoder.toRand [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ξ]
    (f : CausalCoder 𝒳 𝒴) : RandCausalCoder 𝒳 𝒴 Ξ where
  enc t z := f.enc t z.1
  measurable_enc t := (f.measurable_enc t).comp measurable_fst
  countable_range t := (f.countable_range t).mono (by rintro _ ⟨z, rfl⟩; exact ⟨z.1, rfl⟩)

/-- The causal rate-distortion function in bits per sample: the infimum of the operational rate over
deterministic causal coders with average distortion at most `D`. -/
noncomputable def causalRD [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (d : 𝒳 → 𝒴 → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ⨅ (f : CausalCoder 𝒳 𝒴) (_ : avgDist μ d X (f.out X) ≤ ENNReal.ofReal D), rateBits μ (f.out X)

/-- The stationary binary symmetric Markov source with flip probability `p`: uniform start, and the
flip indicator `X_{t+1} ⊕ X_t` is Bernoulli(`p`) and independent of `(X_1,…,X_t)`. -/
structure IsBSMS [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ) (X : ℕ → Ω → Bool) : Prop where
  measurable : ∀ t, Measurable (X t)
  init : μ.real (X 0 ⁻¹' {true}) = 1 / 2
  flip : ∀ t, μ.real {ω | X (t + 1) ω ≠ X t ω} = p
  indep : ∀ t, IndepFun (hist X (t + 1)) (fun ω => xor (X (t + 1) ω) (X t ω)) μ

/-- The stationary Gauss–Markov source `X_{t+1} = a X_t + W_t`: `X_1 ~ N(0, s2/(1-a²))` and the
innovation is `N(0, s2)` and independent of `(X_1,…,X_t)`. -/
structure IsGaussMarkov [MeasurableSpace Ω] (μ : Measure Ω) (a s2 : ℝ) (X : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (X t)
  init : μ.map (X 0) = gaussianReal 0 (Real.toNNReal (s2 / (1 - a ^ 2)))
  innov : ∀ t, μ.map (fun ω => X (t + 1) ω - a * X t ω) = gaussianReal 0 (Real.toNNReal s2)
  indep : ∀ t, IndepFun (hist X (t + 1)) (fun ω => X (t + 1) ω - a * X t ω) μ

end InfoTheory.PaperProofs.CausalRdGaussMarkov
