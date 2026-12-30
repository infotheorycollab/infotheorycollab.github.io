import InfoTheory.Bridge.CoverThomas
import InfoTheory.External.ProbabilityApproximation.Iid
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Strict-CDF Berry–Esseen for the finite iid product laws used in the
operational channel proofs. -/

namespace InfoTheory.External.ProbabilityApproximation

open InfoTheory.Bridge MeasureTheory ProbabilityTheory Set
open scoped Classical

private theorem integral_finiteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (P : ProbDist A) (v : A → ℝ) :
    (∫ a, v a ∂toMeasure P) = ∑ a, P.pmf a * v a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [measureReal_def, P.nonneg a, smul_eq_mul]

private theorem real_finiteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (P : ProbDist A) (S : Set A) :
    (toMeasure P).real S = ∑ a, if a ∈ S then P.pmf a else 0 := by
  rw [measureReal_def, toMeasure, PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype]
  let w (a : A) : ℝ := if a ∈ S then P.pmf a else 0
  have hnonneg (a : A) : 0 ≤ w a := by dsimp [w]; split_ifs <;> first | apply P.nonneg | exact le_rfl
  have hw (a : A) : S.indicator (toPMF P) a = ENNReal.ofReal (w a) := by
    by_cases ha : a ∈ S <;> simp [w, ha]
  simp only [hw, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnonneg a),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => hnonneg a)] <;> rfl

private theorem pi_finiteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (P : ProbDist A) (n : ℕ) :
    Measure.pi (fun _ : Fin n => toMeasure P) = toMeasure (iidDist P n) := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.pi_singleton, toMeasure_singleton]
  simp only [toMeasure_singleton, iidDist]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => P.nonneg (w i)).symm

/-- The exact strict-CDF bound for a finite product distribution represented
by its probability masses. -/
theorem finite_product_left_cdf_bound {A : Type*} [Fintype A]
    (P : ProbDist A) (f : A → ℝ) (hMean : ∑ a, P.pmf a * f a = 0)
    (n : ℕ) (hn : 0 < n) (hVar : 0 < ∑ a, P.pmf a * f a ^ 2) (x : ℝ) :
    let σ := Real.sqrt ((n : ℝ) * ∑ a, P.pmf a * f a ^ 2)
    |(∑ w : Fin n → A, if (∑ k, f (w k)) / σ < x then (iidDist P n).pmf w else 0) -
      (gaussianReal 0 1).real (Iio x)| ≤
      30 * ((n : ℝ) * ∑ a, P.pmf a * |f a| ^ 3) / σ ^ 3 := by
  letI : MeasurableSpace A := ⊤
  let μ := toMeasure P
  let ν := Measure.pi (fun _ : Fin n => μ)
  let X (k : Fin n) (w : Fin n → A) := f (w k)
  have hf : Measurable f := measurable_of_countable f
  have hX (k : Fin n) : Measurable (X k) := hf.comp (measurable_pi_apply k)
  have hIndep : iIndepFun X ν :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf.aemeasurable)
  have hIID (k : Fin n) : IdentDistrib (X k) f ν μ := by
    have hCoord : IdentDistrib (fun w : Fin n → A => w k) id ν μ :=
      ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
        by simpa using (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq⟩
    exact hCoord.comp hf
  have hm : (∫ a, f a ∂μ) = 0 := (integral_finiteLaw P f).trans hMean
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    Integrable.of_finite
  have hv : variance f μ = ∑ a, P.pmf a * f a ^ 2 := by
    rw [variance_eq_integral hf.aemeasurable]
    simpa only [hm, sub_zero] using integral_finiteLaw P (fun a => f a ^ 2)
  have hvPos : 0 < variance f μ := hv.symm ▸ hVar
  have h :=
    finite_iid_left_cdf_bound ν μ X f hX hIndep hIID hm hf₂ hvPos
      Integrable.of_finite (by simpa only [Fintype.card_fin] using hn) x
  have hν : ν = toMeasure (iidDist P n) := pi_finiteLaw P n
  simpa only [Fintype.card_fin, hv, hν, real_finiteLaw, Set.mem_setOf_eq, X, μ, integral_finiteLaw]
    using h

run_cmd do
  let axioms ← Lean.collectAxioms ``finite_product_left_cdf_bound
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The finite-product CDF bound depends on disallowed axioms: {extra}"

end InfoTheory.External.ProbabilityApproximation
