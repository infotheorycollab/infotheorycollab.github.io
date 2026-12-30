import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.BoundLog
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

namespace Ent
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem test_integrable (P Q M : Measure Ω) [IsProbabilityMeasure M] (n : ℕ) :
    Integrable (test P Q n) M :=
  (integrable_const (n:ℝ)).mono' (test_meas P Q n).aestronglyMeasurable
    (Eventually.of_forall fun x => cut_bound n _)

theorem test_exp_int (P Q : Measure Ω) [IsProbabilityMeasure Q] (n : ℕ) :
    Integrable (fun x => exp (test P Q n x)) Q := by
  refine (integrable_const (exp n)).mono' (test_meas P Q n).exp.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (cut_bound n _))

theorem exp_cost (ha : P ≪ Q) (n : ℕ) :
    (∫ x, exp (test P Q n x) - 1 ∂Q) ≤ exp (-(n:ℝ)) := by
  have hi : Integrable (fun x => (P.rnDeriv Q x).toReal) Q := Measure.integrable_toReal_rnDeriv
  have he := test_exp_int P Q n
  have hl := integral_mono he (hi.add (integrable_const (exp (-(n:ℝ)))))
    (fun x => cut_exp n ENNReal.toReal_nonneg)
  simp only [Pi.add_apply] at hl
  rw [integral_add hi (integrable_const _),Measure.integral_toReal_rnDeriv ha] at hl
  rw [integral_sub he (integrable_const _)]
  simp at hl ⊢
  linarith

/-- Lower semicontinuity for convergence of bounded measurable tests.
It suffices to have finite divergence at the limit. -/
theorem lower_kl {ι : Type*} {l : Filter ι} [l.NeBot] (M : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (M i)] (hd : klDiv P Q ≠ ∞)
    (h : ∀ f : Ω → ℝ, Measurable f → ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      Tendsto (fun i => ∫ x, f x ∂M i) l (𝓝 (∫ x, f x ∂P))) :
    klDiv P Q ≤ liminf (fun i => klDiv (M i) Q) l := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hd
  have ht := (recover ha hi).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hv : Tendsto (fun n => ENNReal.ofReal ((∫ x, test P Q n x ∂P) - exp (-(n:ℝ))))
      atTop (𝓝 (klDiv P Q)) := by
    simpa [Function.comp_def,klDiv_of_ac_of_integrable ha hi] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  refine le_of_tendsto hv (Eventually.of_forall fun n => ?_)
  have hx := (h _ (test_meas P Q n) n (fun x => cut_bound n _)).sub_const (exp (-(n:ℝ)))
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.ge.trans
    (liminf_le_liminf (Eventually.of_forall fun i => ?_))
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left (exp_cost ha n) _)).trans
    (test_bound (test_integrable P Q (M i) n) ((test_exp_int P Q n).sub (integrable_const _)))

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.test_integrable, ``Ent.test_exp_int, ``Ent.exp_cost, ``Ent.lower_kl] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
