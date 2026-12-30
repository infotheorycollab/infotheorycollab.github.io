import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakConverse
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IidThreshold
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScore
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScoreAC

/-! Integrable energy and likelihood tests for superposition coding. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

open InfoTheory.PaperProofs.MimoIcConstantDof

/-- Under strict power slack the probability of replacing a codeword by
zero tends to zero. Only the input second moment is required. -/
theorem fadingWordEnergy_iid_outage_of_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {p : ℝ} (hi : Integrable (fun z => ‖z‖^2) ν) (hp : (∫ z, ‖z‖^2 ∂ν) < p) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν)
      {x | (n : ℝ)*p < fadingWordEnergy x}) atTop (𝓝 0) := by
  have ht := iid_threshold_P ν (fun z => -(‖z‖^2)) (by fun_prop) hi.neg (-p)
    (by rw [integral_neg]; exact neg_lt_neg hp)
  have hr : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | (n : ℝ)*p < fadingWordEnergy x}) atTop (𝓝 0) := by
    simpa only [Finset.sum_neg_distrib, mul_neg, neg_lt_neg_iff, fadingWordEnergy] using ht
  have ht' := (ENNReal.continuous_ofReal.tendsto 0).comp hr
  rw [ENNReal.ofReal_zero] at ht'
  refine ht'.congr fun n => ?_
  rw [Function.comp_apply, ofReal_measureReal]

/-- A test for any class of competitors with count eventually bounded by
exp(nR), or no competitors. The latter includes the inactive-message cases. -/
theorem fading_iid_competitor_test {X : Type} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (k : ℕ → ℕ)
    (hk : (∀ᶠ n in atTop, k n = 0) ∨
      ∃ R : ℝ, ENNReal.ofReal R < klDiv P Q ∧
        ∀ᶠ n in atTop, (k n : ℝ) ≤ Real.exp ((n : ℝ)*R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → X), MeasurableSet S ∧
      (Measure.pi (fun _ : Fin n => P)).real Sᶜ +
        (k n : ℝ) * (Measure.pi (fun _ : Fin n => Q)).real S < ε := by
  rcases hk with hz | ⟨R,hR,hk⟩
  · filter_upwards [hz] with n hn
    exact ⟨Set.univ, MeasurableSet.univ, by simpa [hn] using hε⟩
  have hs : ∃ f : X → ℝ, Measurable f ∧ Integrable f P ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q) ≤ 1 ∧ R < ∫ x, f x ∂P := by
    by_cases hac : P ≪ Q
    · exact exists_information_score_of_ac P Q R hR hac
    · exact exists_information_score_of_not_ac P Q R hac
  obtain ⟨f,hf,hi,he,hm⟩ := hs
  obtain ⟨r,hRr,hr⟩ := exists_between hm
  have ht : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (R - r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
      (sub_neg.mpr hRr))
  have hlim := (iid_threshold_P P f hf hi r hr).add ht
  rw [zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hε,hk] with n hn hkn
  let S := {x : Fin n → X | (n : ℝ) * r ≤ ∑ i, f (x i)}
  refine ⟨S, measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))), ?_⟩
  have hcomp : Sᶜ = {x : Fin n → X | ∑ i, f (x i) < (n : ℝ) * r} := by
    ext x
    simp [S]
  rw [hcomp]
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) hn
  calc
    _ ≤ Real.exp ((n : ℝ) * R) * Real.exp (-(n : ℝ) * r) :=
      mul_le_mul hkn (iid_threshold_Q Q f hf he n r) measureReal_nonneg (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * (R - r)) := by rw [← Real.exp_add, neg_mul, mul_sub, sub_eq_add_neg]

open Lean in
run_cmd do
  for result in #[``fadingWordEnergy_iid_outage_of_integrable, ``fading_iid_competitor_test] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
