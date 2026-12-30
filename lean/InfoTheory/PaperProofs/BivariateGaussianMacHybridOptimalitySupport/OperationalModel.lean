import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The matched-bandwidth Gaussian MAC and its operational distortion criterion. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

abbrev MacBlock (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The common Gaussian block, two private source blocks, and channel noise. -/
abbrev MacLatents (n : ℕ) := Fin 4 → MacBlock n

def macLatentLaw (n : ℕ) : Measure (MacLatents n) :=
  Measure.pi fun _ : Fin 4 => stdGaussian (MacBlock n)

instance (n : ℕ) : IsProbabilityMeasure (macLatentLaw n) := by
  unfold macLatentLaw
  infer_instance

theorem macLatentCoordinate_preserving (n : ℕ) (i : Fin 4) :
    MeasurePreserving (fun w : MacLatents n => w i) (macLatentLaw n)
      (stdGaussian (MacBlock n)) :=
  measurePreserving_eval (μ := fun _ : Fin 4 => stdGaussian (MacBlock n)) i

theorem macLatentCoordinates_independent (n : ℕ) :
    iIndepFun (fun i : Fin 4 => fun w : MacLatents n => w i) (macLatentLaw n) := by
  exact iIndepFun_pi (μ := fun _ : Fin 4 => stdGaussian (MacBlock n))
    (X := fun _ => id) fun _ => measurable_id.aemeasurable

theorem macLatentCoordinates_gaussian (n : ℕ) :
    HasGaussianLaw (id : MacLatents n → MacLatents n) (macLatentLaw n) := by
  apply iIndepFun.hasGaussianLaw _ (macLatentCoordinates_independent n)
  intro i
  refine ⟨(macLatentCoordinate_preserving n i).measurable.aemeasurable, ?_⟩
  rw [(macLatentCoordinate_preserving n i).map_eq]
  infer_instance

def macPrivateIndex (i : Fin 2) : Fin 4 := ⟨i.val + 1, by omega⟩

/-- User `i` observes the sum of the common Gaussian component and its own
independent private component. Both source variances are normalized to one. -/
def macSource {n : ℕ} (ρ : ℝ) (i : Fin 2) (w : MacLatents n) : MacBlock n :=
  Real.sqrt ρ • w 0 + Real.sqrt (b ρ) • w (macPrivateIndex i)

theorem macSource_measurable {n : ℕ} (ρ : ℝ) (i : Fin 2) :
    Measurable (macSource (n := n) ρ i) := by
  unfold macSource
  fun_prop

/-- Deterministic matched-bandwidth encoders and reconstructions. -/
structure GaussianMacCode (n : ℕ) where
  encode : Fin 2 → MacBlock n → MacBlock n
  decode : Fin 2 → MacBlock n → MacBlock n
  measurable_encode : ∀ i, Measurable (encode i)
  measurable_decode : ∀ i, Measurable (decode i)

namespace GaussianMacCode

variable {n : ℕ}

def input (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) (w : MacLatents n) : MacBlock n :=
  code.encode i (macSource ρ i w)

theorem measurable_input (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) :
    Measurable (code.input ρ i) :=
  (code.measurable_encode i).comp (macSource_measurable ρ i)

def output (code : GaussianMacCode n) (ρ : ℝ) (w : MacLatents n) : MacBlock n :=
  code.input ρ 0 w + code.input ρ 1 w + w 3

theorem measurable_output (code : GaussianMacCode n) (ρ : ℝ) :
    Measurable (code.output ρ) :=
  ((code.measurable_input ρ 0).add (code.measurable_input ρ 1)).add (measurable_pi_apply 3)

def power (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ w, ENNReal.ofReal (‖code.input ρ i w‖ ^ 2) ∂macLatentLaw n) / (n : ℝ≥0∞)

/-- The normalized squared reconstruction error, allowing infinite distortion
for a measurable decoder with unbounded second moment. -/
def distortion (code : GaussianMacCode n) (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ w, ENNReal.ofReal (‖macSource ρ i w - code.decode i (code.output ρ w)‖ ^ 2)
    ∂macLatentLaw n) / (n : ℝ≥0∞)

end GaussianMacCode

/-- A sequence of codes under the common power budget, with the limsup
distortion constraints expressed by eventual inequalities at every tolerance. -/
def MacDistortionsAchievable (ρ p : ℝ) (D : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∃ code : ∀ n : ℕ, GaussianMacCode n,
    (∀ n, 0 < n → ∀ i, (code n).power ρ i ≤ ENNReal.ofReal p) ∧
    ∀ i ε, 0 < ε → ∀ᶠ n in atTop, (code n).distortion ρ i ≤ ENNReal.ofReal (D i + ε)

def macOptimalDistortion (ρ p : ℝ) : ℝ :=
  sInf {D | MacDistortionsAchievable ρ p (fun _ => D)}

theorem macDistortionsAchievable_mono_power {ρ p q : ℝ} {D : Fin 2 → ℝ}
    (h : MacDistortionsAchievable ρ p D) (hpq : p ≤ q) : MacDistortionsAchievable ρ q D := by
  obtain ⟨hD, code, hPower, hDist⟩ := h
  exact ⟨hD, code, fun n hn i => (hPower n hn i).trans (ENNReal.ofReal_le_ofReal hpq), hDist⟩

theorem macDistortionsAchievable_mono_distortion {ρ p : ℝ} {D E : Fin 2 → ℝ}
    (h : MacDistortionsAchievable ρ p D) (hDE : ∀ i, D i ≤ E i) :
    MacDistortionsAchievable ρ p E := by
  obtain ⟨hD, code, hPower, hDist⟩ := h
  exact ⟨fun i => (hD i).trans (hDE i), code, hPower,
    fun i ε hε => (hDist i ε hε).mono fun _ hBound =>
      hBound.trans (ENNReal.ofReal_le_ofReal (add_le_add (hDE i) le_rfl))⟩

theorem macOptimalDistortion_le {ρ p D : ℝ} (h : MacDistortionsAchievable ρ p (fun _ => D)) :
    macOptimalDistortion ρ p ≤ D := by
  exact csInf_le ⟨0, fun d hd => hd.1 0⟩ h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
