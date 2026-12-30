import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.CountableKL
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Distributions.Poisson.Basic

/-! The peak-limited Poisson channel on Borel input laws and its binary reference output. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
open InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The Poisson output law at a nonnegative total intensity. -/
def poissonIntensityLaw (u : ℝ) : Measure ℕ := poissonMeasure u.toNNReal

instance (u : ℝ) : IsProbabilityMeasure (poissonIntensityLaw u) := by
  unfold poissonIntensityLaw
  infer_instance

lemma poissonIntensityLaw_real_singleton {u : ℝ} (hu : 0 ≤ u) (y : ℕ) :
    (poissonIntensityLaw u).real {y} = poissonPmf u y := by
  simp only [poissonIntensityLaw, poissonMeasure_real_singleton, Real.coe_toNNReal _ hu, poissonPmf]

/-- The channel with dark current `lam`, sending nonnegative `x` to Poisson(`lam + x`). -/
def poissonBorelKernel (lam : ℝ) : Kernel ℝ ℕ where
  toFun x := poissonIntensityLaw (lam + x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hr : Continuous (fun x : ℝ => ((lam + x).toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_const.add continuous_id))
    simp only [poissonIntensityLaw, poissonMeasure, Measure.sum_apply _ hs, Measure.smul_apply,
      smul_eq_mul]
    refine Measurable.tsum fun n => ?_
    exact (ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.comp hr.neg).mul (hr.pow n)).div_const _).measurable).mul measurable_const

@[simp] lemma poissonBorelKernel_apply (lam x : ℝ) :
    poissonBorelKernel lam x = poissonIntensityLaw (lam + x) := rfl

instance (lam : ℝ) : IsMarkovKernel (poissonBorelKernel lam) := ⟨fun x => by
  change IsProbabilityMeasure (poissonIntensityLaw (lam + x))
  infer_instance⟩

/-- The actual output mixture for a Borel input law. -/
def poissonBorelOutput (lam : ℝ) (P : Measure ℝ) : Measure ℕ := poissonBorelKernel lam ∘ₘ P

instance (lam : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (poissonBorelOutput lam P) := by
  unfold poissonBorelOutput
  infer_instance

/-- Mutual information of an arbitrary input law, as the joint-to-product divergence. -/
def poissonBorelInfo (lam : ℝ) (P : Measure ℝ) : ℝ≥0∞ :=
  klDiv (P ⊗ₘ poissonBorelKernel lam) (P.prod (poissonBorelOutput lam P))

private lemma poissonBorel_klDiv_swap (J : Measure (ℝ × ℕ)) [IsProbabilityMeasure J]
    (R : Measure ℕ) [IsProbabilityMeasure R] :
    klDiv (J.map Prod.swap) (R.prod J.fst) = klDiv J (J.fst.prod R) := by
  apply le_antisymm
  · simpa only [Measure.prod_swap] using klDiv_map_le J (J.fst.prod R) measurable_swap
  · have h := klDiv_map_le (J.map Prod.swap) (R.prod J.fst) measurable_swap
    rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : ℝ × ℕ → ℝ × ℕ) = id from rfl, Measure.map_id] at h
    exact h

/-- The conditional divergence to a reference output is mutual information plus the
output divergence to that reference. -/
theorem poissonBorelInfo_add_klDiv_output (lam : ℝ) (P : Measure ℝ) (R : Measure ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    poissonBorelInfo lam P + klDiv (poissonBorelOutput lam P) R =
      ∫⁻ x, klDiv (poissonBorelKernel lam x) R ∂P := by
  let J := P ⊗ₘ poissonBorelKernel lam
  have h := klDiv_compProd_eq_add (J.map Prod.swap).fst R
    (J.map Prod.swap).condKernel (Kernel.const ℕ J.fst)
  have hs : (J.map Prod.swap).fst = poissonBorelOutput lam P := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]; rfl
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const, hs,
    poissonBorel_klDiv_swap, poissonBorel_klDiv_swap] at h
  have hf : J.fst = P := Measure.fst_compProd P (poissonBorelKernel lam)
  rw [hf] at h
  have h2 : klDiv J (P.prod R) = ∫⁻ x, klDiv (poissonBorelKernel lam x) R ∂P := by
    rw [← Measure.compProd_const, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
    rfl
  rw [← h2, h, add_comm]
  rfl

/-- An endpoint input law with upper endpoint weight `p`. -/
def poissonBorelBinaryInput (A p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac A

lemma poissonBorelBinaryInput_prob {A p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (poissonBorelBinaryInput A p) := by
  constructor
  simp only [poissonBorelBinaryInput, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- The reference output is the Poisson mixture at `0` and `A`. -/
def poissonBinaryLaw (lam A p : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - p) • poissonIntensityLaw lam +
    ENNReal.ofReal p • poissonIntensityLaw (lam + A)

private lemma poissonBorelOutput_dirac (lam x : ℝ) :
    poissonBorelOutput lam (Measure.dirac x) = poissonBorelKernel lam x := by
  ext s hs
  change (Measure.dirac x).bind (poissonBorelKernel lam) s = poissonBorelKernel lam x s
  rw [Measure.bind_apply hs (poissonBorelKernel lam).aemeasurable, lintegral_dirac]

@[simp] theorem poissonBorelOutput_binary (lam A p : ℝ) :
    poissonBorelOutput lam (poissonBorelBinaryInput A p) = poissonBinaryLaw lam A p := by
  unfold poissonBorelOutput poissonBorelBinaryInput
  rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
  change ENNReal.ofReal (1 - p) • poissonBorelOutput lam (Measure.dirac 0) +
    ENNReal.ofReal p • poissonBorelOutput lam (Measure.dirac A) = poissonBinaryLaw lam A p
  simp only [poissonBorelOutput_dirac, poissonBorelKernel_apply, poissonBinaryLaw, add_zero]

lemma poissonBinaryLaw_prob {lam A p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (poissonBinaryLaw lam A p) := by
  letI := poissonBorelBinaryInput_prob (A := A) hp0 hp1
  rw [← poissonBorelOutput_binary]
  infer_instance

lemma poissonBinaryLaw_real_singleton {lam A p : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ) :
    (poissonBinaryLaw lam A p).real {y} = twoPointQ lam A p y := by
  have h0 : (ENNReal.ofReal (1 - p) • poissonIntensityLaw lam) {y} ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h1 : (ENNReal.ofReal p • poissonIntensityLaw (lam + A)) {y} ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  unfold poissonBinaryLaw twoPointQ
  rw [measureReal_add_apply h0 h1]
  simp only [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  exact congrArg₂ (· + ·)
    (congrArg ((1 - p) * ·) (poissonIntensityLaw_real_singleton hlam y))
    (congrArg (p * ·) (poissonIntensityLaw_real_singleton (add_nonneg hlam hA) y))

/-- Identify the kernel divergence with the series used in the pointwise secant bound. -/
theorem klDiv_poissonIntensityLaw_binary {lam A p x : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    klDiv (poissonIntensityLaw (lam + x)) (poissonBinaryLaw lam A p) =
      ENNReal.ofReal (poissonKL (lam + x) (twoPointQ lam A p)) := by
  letI := poissonBinaryLaw_prob (lam := lam) (A := A) hp0.le hp1.le
  have hq (y : ℕ) : 0 < twoPointQ lam A p y := by
    exact add_pos (mul_pos (sub_pos.mpr hp1) (poissonPmf_pos hlam _))
      (mul_pos hp0 (poissonPmf_pos (by positivity) _))
  have hac : poissonIntensityLaw (lam + x) ≪ poissonBinaryLaw lam A p :=
    ac_of_singleton fun y hy => False.elim <| (hq y).ne' (by
      rw [← poissonBinaryLaw_real_singleton hlam.le hA.le hp0.le hp1.le,
        Measure.real_def, hy, ENNReal.toReal_zero])
  let w : InfoTheory.ProbDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hs := summable_relativeTerm_outputPmf_twoPointQ hlam hA hp0 hp1
    (fun _ : Fin 1 => x) (fun _ => hx) w
  have hsum : Summable (fun y => relativeTerm (poissonPmf (lam + x) y) (twoPointQ lam A p y)) := by
    simpa [outputPmf, w, add_comm x lam] using hs
  rw [klDiv_eq_tsum_klTerm _ _ hac, poissonKL, countableRelativeEntropy,
    ENNReal.ofReal_tsum_of_nonneg (fun y => relativeTerm_nonneg
      (poissonPmf_nonneg (add_nonneg hlam.le hx) y) (hq y)) hsum]
  refine tsum_congr fun y => ?_
  rw [poissonIntensityLaw_real_singleton (add_nonneg hlam.le hx),
    poissonBinaryLaw_real_singleton hlam.le hA.le hp0.le hp1.le]
  congr 1
  rw [klTerm, relativeTerm, Real.log_div (poissonPmf_pos (by positivity : 0 < lam + x) y).ne' (hq y).ne']
  ring

open Lean in
run_cmd do
  for result in #[``poissonBorelInfo_add_klDiv_output, ``poissonBorelOutput_binary,
      ``klDiv_poissonIntensityLaw_binary] do
    let extra := (← Lean.collectAxioms result).filter
      (fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
