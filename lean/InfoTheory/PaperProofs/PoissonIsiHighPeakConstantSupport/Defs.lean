import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The two-tap Poisson channel with intersymbol interference: definitions

An input path is `x : Fin (n + 1) → ℝ`, with `x 0 = X_0` and `x t = X_t`; the output
`y : Fin n → ℕ` has `y t = Y_{t+1}`.  Given the inputs the outputs are independent and `Y_t` is
Poisson with mean `l0 + p0 X_t + p1 X_{t-1}`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- Conditional mean of the output `Y_{t+1}` given the inputs `X_0, ..., X_n`. -/
def outMean (l0 p0 p1 : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Fin n) : ℝ :=
  l0 + p0 * x t.succ + p1 * x t.castSucc

/-- Law of the output block given the inputs: independent Poisson counts. -/
def isiLaw (l0 p0 p1 : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun t => poissonMeasure (outMean l0 p0 p1 x t).toNNReal

instance (l0 p0 p1 : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IsProbabilityMeasure (isiLaw l0 p0 p1 x) := by unfold isiLaw; infer_instance

lemma measurable_outMean (l0 p0 p1 : ℝ) {n : ℕ} (t : Fin n) :
    Measurable fun x : Fin (n + 1) → ℝ => outMean l0 p0 p1 x t := by
  unfold outMean; fun_prop

lemma measurable_isiLaw (l0 p0 p1 : ℝ) (n : ℕ) :
    Measurable (isiLaw l0 p0 p1 : (Fin (n + 1) → ℝ) → Measure (Fin n → ℕ)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : ∀ x : Fin (n + 1) → ℝ, isiLaw l0 p0 p1 x s =
      ∑' y : Fin n → ℕ, s.indicator (fun y => ∏ t, poissonMeasure
        (outMean l0 p0 p1 x t).toNNReal {y t}) y := by
    intro x
    rw [← Measure.tsum_indicator_apply_singleton _ s hs]
    congr 1; ext y
    by_cases hy : y ∈ s <;> simp [hy, isiLaw, Measure.pi_singleton]
  simp_rw [h]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  refine Measurable.iSup fun F => Finset.measurable_sum F fun y _ => ?_
  by_cases hy : y ∈ s
  · simp only [hy, Set.indicator_of_mem]
    refine Finset.measurable_prod _ fun t _ => ?_
    simp_rw [poissonMeasure_singleton]
    have := measurable_outMean l0 p0 p1 t
    fun_prop
  · simp [hy]

/-- The channel used for `n` output symbols, with a free initial input `X_0`. -/
def isiChannel (l0 p0 p1 : ℝ) (n : ℕ) : Kernel (Fin (n + 1) → ℝ) (Fin n → ℕ) :=
  ⟨isiLaw l0 p0 p1, measurable_isiLaw l0 p0 p1 n⟩

@[simp] lemma isiChannel_apply (l0 p0 p1 : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    isiChannel l0 p0 p1 n x = isiLaw l0 p0 p1 x := rfl

instance (l0 p0 p1 : ℝ) (n : ℕ) : IsMarkovKernel (isiChannel l0 p0 p1 n) :=
  ⟨fun x => by rw [isiChannel_apply]; infer_instance⟩

/-- Prepend the initial input `X_0 = 0`. -/
def startZero {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 0 x

lemma measurable_startZero {n : ℕ} : Measurable (startZero : (Fin n → ℝ) → _) := by
  refine Measurable.of_eval fun t => ?_
  refine Fin.cases ?_ (fun i => ?_) t
  · simp [startZero]
  · simpa [startZero] using measurable_pi_apply i

/-- The channel used for `n` symbols from the empty state `X_0 = 0`. -/
def isiChannelZero (l0 p0 p1 : ℝ) (n : ℕ) : Kernel (Fin n → ℝ) (Fin n → ℕ) :=
  (isiChannel l0 p0 p1 n).comap startZero measurable_startZero

@[simp] lemma isiChannelZero_apply (l0 p0 p1 : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    isiChannelZero l0 p0 p1 n x = isiLaw l0 p0 p1 (startZero x) := rfl

instance (l0 p0 p1 : ℝ) (n : ℕ) : IsMarkovKernel (isiChannelZero l0 p0 p1 n) := by
  unfold isiChannelZero; infer_instance

/-- Mutual information (in nats) between the input and the output of a channel `W` under the
input law `P`, for general alphabets. -/
def info {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X)
    (W : Kernel X Y) : ℝ≥0∞ := klDiv (P ⊗ₘ W) (P.prod (W ∘ₘ P))

/-- Probability laws of an input block under the peak constraint `0 ≤ X_t ≤ A`. -/
structure PeakLaw (A : ℝ) {m : ℕ} (P : Measure (Fin m → ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  peak : ∀ᵐ x ∂P, ∀ t, x t ∈ Set.Icc 0 A

/-- `C_n(A) = (1/n) sup I(X^n; Y^n)`, with `X_0 = 0`. -/
def capN (l0 p0 p1 A : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (⨆ (P : Measure (Fin n → ℝ)) (_ : PeakLaw A P), info P (isiChannelZero l0 p0 p1 n)) / n

/-- `C_n^+(A) = (1/n) sup I(X_0^n; Y^n)`, where the transmitter also chooses `X_0`. -/
def capFree (l0 p0 p1 A : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (⨆ (P : Measure (Fin (n + 1) → ℝ)) (_ : PeakLaw A P), info P (isiChannel l0 p0 p1 n)) / n

/-- The integral operator with kernel `(p0 y + p1 x)^{-1/2}` on `[0,1]`. -/
def Kop (p0 p1 : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (Real.sqrt (p0 * y + p1 * x))⁻¹ * f y

/-- Entropy (in nats) of the Poisson law with mean `m`. -/
def poissonEntropy (m : ℝ) : ℝ :=
  ∫ y, -Real.log ((poissonMeasure m.toNNReal).real {y}) ∂poissonMeasure m.toNNReal

/-- Mean-square error of the square-root transform, `β(m) = E (2√Y - 2√m)²`. -/
def sqrtError (m : ℝ) : ℝ :=
  ∫ y : ℕ, (2 * Real.sqrt y - 2 * Real.sqrt m) ^ 2 ∂poissonMeasure m.toNNReal

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
