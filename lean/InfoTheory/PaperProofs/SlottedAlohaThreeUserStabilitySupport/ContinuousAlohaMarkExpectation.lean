import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisStep
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Lean.Util.CollectAxioms

/-! Identification of bounded test integrals under the operational
continuous-time queue law with the Poisson mixture of mark expectations. -/

open MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem bounded_pmf_integrable {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (D : PMF X) (f : X → ℝ) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f D.toMeasure :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)

private theorem integral_pmf_bind_bounded {Z X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (D : PMF Z) (K : Z → PMF X) (f : X → ℝ) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂(D.bind K).toMeasure) = ∑' z, (D z).toReal * ∫ x, f x ∂(K z).toMeasure := by
  have he : (D.bind K).toMeasure = Measure.sum (fun z => D z • (K z).toMeasure) := by
    ext S hS
    rw [PMF.toMeasure_bind_apply _ _ _ hS, Measure.sum_apply _ hS]
    rfl
  have hi := bounded_pmf_integrable (D.bind K) f hB
  rw [he] at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_smul_measure, smul_eq_mul]

private theorem marked_list_integral {m : ℕ} {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (D : PMF (AlohaCTMark m)) (u : X → AlohaCTMark m → X)
    (f : X → ℝ) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (n : ℕ) (q : X) :
    (∫ x, f x ∂((alohaCTMarkList D n).map (List.foldl u q)).toMeasure) =
      (harrisMarkStep (fun z => (D z).toReal) u)^[n] f q := by
  induction n generalizing q with
  | zero =>
    rw [alohaCTMarkList, PMF.pure_map, PMF.toMeasure_pure, integral_dirac]
    rfl
  | succ n ih =>
    rw [alohaCTMarkList, PMF.map_bind, integral_pmf_bind_bounded _ _ f hB, tsum_fintype,
      Function.iterate_succ_apply']
    unfold harrisMarkStep
    apply Finset.sum_congr rfl
    intro z _
    rw [PMF.map_comp]
    exact congrArg ((D z).toReal * ·) (ih (u q z))

/-- The real weights of the actual finite access and clock marks sum to one. -/
theorem aloha_ct_mark_weights_sum {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) :
    ∑ z, (alohaCTMarkLaw rates p₁ p z).toReal = 1 := by
  let D := alohaCTMarkLaw rates p₁ p
  have h := D.tsum_coe
  rw [tsum_fintype] at h
  change ∑ z, (D z).toReal = 1
  rw [← ENNReal.toReal_sum (fun z _ => D.apply_ne_top z), h, ENNReal.toReal_one]

set_option maxHeartbeats 350000 in
/-- The operational Poisson-clock law has exactly the Poisson mixture
expectations of the iterated finite mark step. -/
theorem aloha_ct_law_integral_poisson_marks {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (t : ℝ≥0) (q : AlohaCTState m) (f : AlohaCTState m → ℝ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    let r : ℝ := ↑(alohaCTClockRate rates * t)
    (∫ x, f x ∂(alohaCTLaw rates p₁ p t q).toMeasure) =
      ∑' n, (Real.exp (-r) * r ^ n / n.factorial) *
        (harrisMarkStep (fun z : AlohaCTMark m => (alohaCTMarkLaw rates p₁ p z).toReal)
          (alohaCTUpdate (m := m)))^[n] f q := by
  intro r
  let D := alohaCTMarkLaw rates p₁ p
  rw [alohaCTLaw, alohaCTMarksAtTime, PMF.map_bind, integral_pmf_bind_bounded _ _ f hB]
  apply tsum_congr
  intro n
  rw [marked_list_integral D alohaCTUpdate f hB n q, Measure.toPMF_apply, poissonMeasure_singleton,
    ENNReal.toReal_ofReal (by positivity)]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_mark_weights_sum, ``aloha_ct_law_integral_poisson_marks] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
