module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Tactic.NormNum
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The symbol-spaced Wiener channel with independent Gaussian noise and phase increments. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
namespace ChannelModel

/-- One turn in radians. -/
abbrev turn : ℝ := 2 * Real.pi

instance turn_pos : Fact (0 < turn) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Normalized uniform angle on one period. -/
def uniformAngle : Measure ℝ :=
  (ENNReal.ofReal turn)⁻¹ • volume.restrict (Set.Ioc 0 turn)

instance : IsProbabilityMeasure uniformAngle where
  measure_univ := by
    rw [uniformAngle, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← one_div]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr turn_pos.out).ne' ENNReal.ofReal_ne_top

/-- The unit phasor of an angle. -/
def anglePhasor (θ : ℝ) : Circle := Circle.exp θ

@[fun_prop]
theorem measurable_anglePhasor : Measurable anglePhasor := Circle.exp.continuous.measurable

/-- Uniform law of the unit phasor. -/
def uniformPhase : ProbabilityMeasure Circle :=
  ⟨uniformAngle.map anglePhasor, inferInstance⟩

/-- Wrapped-Gaussian phasor with angle variance `t`. -/
def wrappedPhase (t : ℝ) : ProbabilityMeasure Circle :=
  ⟨(gaussianReal 0 t.toNNReal).map anglePhasor,
    inferInstance⟩

/-- Complex zero-mean Gaussian with variance `p`, with real and imaginary variance `p/2`. -/
def complexGaussian (p : ℝ) : Measure ℂ :=
  let G := gaussianReal 0 (p / 2).toNNReal
  (G.prod G).map Complex.equivRealProdCLM.symm

instance (p : ℝ) : IsProbabilityMeasure (complexGaussian p) := by
  unfold complexGaussian
  infer_instance

/-- Sum of the initial angle and the increments through symbol `k`, indexed from zero. -/
def phaseAngle {n : ℕ} (initial : ℝ) (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  initial + ∑ j : Fin n, if j ≤ k then w j else 0

/-- Channel output when the input, initial angle, increments and noise are given. -/
def output {n : ℕ} (x : Fin n → ℂ) (initial : ℝ) (w : Fin n → ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => x k * (anglePhasor (phaseAngle initial w k) : ℂ) + z k

/-- Independent initial angle, Gaussian increments and Gaussian noise. -/
def noiseLaw (n : ℕ) (initial : Measure ℝ) (t : ℝ) :
    Measure (ℝ × (Fin n → ℝ) × (Fin n → ℂ)) :=
  initial.prod ((Measure.pi (fun _ : Fin n => gaussianReal 0 t.toNNReal)).prod
    (Measure.pi (fun _ : Fin n => complexGaussian 1)))

instance (n : ℕ) (initial : Measure ℝ) [IsProbabilityMeasure initial] (t : ℝ) :
    IsProbabilityMeasure (noiseLaw n initial t) := by
  unfold noiseLaw
  infer_instance

/-- Mutual information in nats for an input/output joint law. -/
def jointInformation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (xy : Measure (X × Y)) : ℝ≥0∞ :=
  InformationTheory.klDiv xy ((xy.map Prod.fst).prod (xy.map Prod.snd))

/-- Block input/output law with an independent initial phase of the specified law. -/
def blockLaw {n : ℕ} (input : ProbabilityMeasure (Fin n → ℂ)) (initial : Measure ℝ) (t : ℝ) :
    Measure ((Fin n → ℂ) × (Fin n → ℂ)) :=
  (input.toMeasure.prod (noiseLaw n initial t)).map
    (fun ω => (ω.1, output ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))

/-- Total expected input power, expressed as a nonnegative integral. -/
def inputEnergy {n : ℕ} (input : ProbabilityMeasure (Fin n → ℂ)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∑ k, ‖x k‖ ^ 2) ∂input.toMeasure

/-- Supremal block information under a total expected-power constraint. -/
def blockCapacity (n : ℕ) (initial : Measure ℝ) (P t : ℝ) : ℝ≥0∞ :=
  ⨆ input : {μ : ProbabilityMeasure (Fin n → ℂ) //
      inputEnergy μ ≤ ENNReal.ofReal ((n : ℝ) * P)},
    jointInformation (blockLaw input.val initial t)

/-- Independent complex Gaussian input symbols of variance `P`. -/
def gaussianInput (n : ℕ) (P : ℝ) : ProbabilityMeasure (Fin n → ℂ) :=
  ⟨Measure.pi (fun _ => complexGaussian P), inferInstance⟩

/-- A stationary block starts from a uniform phase. -/
def C_n (n : ℕ) (P t : ℝ) : ℝ≥0∞ := blockCapacity n uniformAngle P t

/-- Giving the initial phase is equivalent to starting at zero after derotation. -/
def G_m (m : ℕ) (P t : ℝ) : ℝ≥0∞ := blockCapacity m (Measure.dirac 0) P t

/-- Mutual information for the stationary block with independent Gaussian inputs. -/
def I_Gauss_n (n : ℕ) (P t : ℝ) : ℝ≥0∞ :=
  jointInformation (blockLaw (gaussianInput n P) uniformAngle t)

/-- Joint law for a phase observation with signal energy `s`. -/
def phaseObservation (μ : ProbabilityMeasure Circle) (s : ℝ) : Measure (Circle × ℂ) :=
  (μ.toMeasure.prod (complexGaussian 1)).map
    (fun ω => (ω.1, (Real.sqrt s : ℂ) * (ω.1 : ℂ) + ω.2))

/-- Phase information for an arbitrary input law on the circle. -/
def J_mu (μ : ProbabilityMeasure Circle) (s : ℝ) : ℝ≥0∞ :=
  jointInformation (phaseObservation μ s)

/-- Phase information for the uniform input phase. -/
def J (s : ℝ) : ℝ≥0∞ := J_mu uniformPhase s

/-- Phase information for the wrapped-Gaussian input phase. -/
def K_t (t s : ℝ) : ℝ≥0∞ := J_mu (wrappedPhase t) s

/-- Shifted logarithmic moment of the noncentral squared output magnitude. -/
def ell_b (b s : ℝ) : ℝ :=
  ∫ z, Real.log (‖(Real.sqrt s : ℂ) + z‖ ^ 2 + b) ∂complexGaussian 1

/-- Wrapped-Gaussian angle law on the additive circle of circumference `2π`. -/
def wrappedAngle (t : ℝ) : Measure (AddCircle turn) :=
  (gaussianReal 0 t.toNNReal).map ((↑) : ℝ → AddCircle turn)

/-- Entropy of the wrapped angle relative to arc length `dθ`, which has total mass `2π`. -/
def h_W (t : ℝ) : ℝ :=
  -∫ θ, Real.log (((wrappedAngle t).rnDeriv volume θ).toReal) ∂wrappedAngle t

@[fun_prop]
theorem measurable_phaseAngle {n : ℕ} (k : Fin n) :
    Measurable (fun (p : ℝ × (Fin n → ℝ)) => phaseAngle p.1 p.2 k) := by
  unfold phaseAngle
  exact measurable_fst.add (Finset.measurable_sum _ fun j _ => by
    split_ifs
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact measurable_const)

@[fun_prop]
theorem measurable_output {n : ℕ} :
    Measurable (fun (ω : (Fin n → ℂ) × ℝ × (Fin n → ℝ) × (Fin n → ℂ)) =>
      output ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) := by
  refine Measurable.of_eval fun k => ?_
  unfold output
  have hθ : Measurable (fun ω : (Fin n → ℂ) × ℝ × (Fin n → ℝ) × (Fin n → ℂ) =>
      phaseAngle ω.2.1 ω.2.2.1 k) :=
    (measurable_phaseAngle k).comp
      ((measurable_fst.comp measurable_snd).prodMk <| measurable_fst.comp <|
        measurable_snd.comp measurable_snd)
  exact (((measurable_pi_apply k).comp measurable_fst).mul
    (Circle.measurable_coe.comp (measurable_anglePhasor.comp hθ))).add
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

instance {n : ℕ} (input : ProbabilityMeasure (Fin n → ℂ)) (initial : Measure ℝ)
    [IsProbabilityMeasure initial] (t : ℝ) : IsProbabilityMeasure (blockLaw input initial t) := by
  unfold blockLaw
  infer_instance

/-- The input marginal of the block law is the prescribed input law. -/
theorem blockLaw_map_fst {n : ℕ} (input : ProbabilityMeasure (Fin n → ℂ))
    (initial : Measure ℝ) [IsProbabilityMeasure initial] (t : ℝ) :
    (blockLaw input initial t).map Prod.fst = input.toMeasure := by
  rw [blockLaw, Measure.map_map measurable_fst (measurable_fst.prodMk measurable_output)]
  change (input.toMeasure.prod (noiseLaw n initial t)).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem phaseObservation_zero (μ : ProbabilityMeasure Circle) :
    phaseObservation μ 0 = μ.toMeasure.prod (complexGaussian 1) := by
  unfold phaseObservation
  simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add, Prod.eta]
  exact Measure.map_id

theorem J_mu_zero (μ : ProbabilityMeasure Circle) : J_mu μ 0 = 0 := by
  rw [J_mu, phaseObservation_zero, jointInformation]
  simp [Measure.map_fst_prod, Measure.map_snd_prod, InformationTheory.klDiv_self]

theorem J_zero : J 0 = 0 := J_mu_zero uniformPhase

theorem Kt_zero (t : ℝ) : K_t t 0 = 0 := J_mu_zero (wrappedPhase t)

end ChannelModel
end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
