import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossNoiseMoment

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

theorem mimoSmoothedCrossLaw_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ)
    (t : Fin n) (i : Fin (mimoQuadratureCount N)) :
    Integrable (fun x => (x t i)^2) (mimoSmoothedCrossLaw code H j δ) := by
  let X := Measure.pi (mimoCodeUserLaw code)
  let U := Measure.pi (fun _ : Fin K => tinNoiseLaw K M)
  let W := Measure.pi (fun _ : Fin n => U)
  let A : (Fin K → Fin n → Fin M → ℂ) → (Fin n → Fin (mimoQuadratureCount N) → ℝ) := fun x t =>
    mimoCrossPackedMap H j (mimoPackCrossInputs j (fun k => x k t))
  let b : (Fin K → TinNoiseIndex K M → ℝ) → ℝ := fun z =>
    mimoCrossPackedMap H j (fun q => (mimoCrossUserNoiseQuadratures j z (q,false) : ℂ) +
      (mimoCrossUserNoiseQuadratures j z (q,true) : ℂ)*Complex.I) i
  have hA : Measurable A := by unfold A mimoPackCrossInputs; fun_prop
  have hb : Measurable b := by unfold b mimoCrossUserNoiseQuadratures; fun_prop
  have hI : Integrable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2)
      (mimoInterferenceLaw code H j) := by
    have h := mimoInterferenceJoint_moments code H j t i
    unfold mimoInterferenceJoint at h
    exact (integrable_map_measure (show AEStronglyMeasurable
      (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) _ from
        (show Measurable (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) by fun_prop).aestronglyMeasurable)
      (by fun_prop : Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => ((),x))).aemeasurable).1 h
  rw [mimoInterferenceLaw_eq_codeInputs] at hI
  have hAx : Integrable (fun x => (A x t i)^2) X :=
    (integrable_map_measure (show AEStronglyMeasurable
      (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) _ from
        (show Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) by fun_prop).aestronglyMeasurable)
      hA.aemeasurable).1 hI
  have hU : Integrable (fun z => (b z)^2) U := mimoCrossUserNoise_coordinate_sq H j i
  have heval : W.map (fun z => z t) = U := by rw [Measure.pi_map_eval]; simp [W,U]
  rw [← heval] at hU
  have hW : Integrable (fun z => (b (z t))^2) W :=
    (integrable_map_measure (hb.pow_const 2).aestronglyMeasurable (measurable_pi_apply t).aemeasurable).1 hU
  have hAprod : Integrable (fun z : (Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ) => (A z.1 t i)^2) (X.prod W) := hAx.comp_fst W
  have hBprod : Integrable (fun z : (Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ) => (b (z.2 t))^2) (X.prod W) := hW.comp_snd X
  have ma : MemLp (fun z : (Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ) => A z.1 t i) 2 (X.prod W) :=
    (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp ((measurable_pi_apply t).comp
      (hA.comp measurable_fst))).aestronglyMeasurable).2 hAprod
  have mb : MemLp (fun z : (Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ) => b (z.2 t)) 2 (X.prod W) :=
    (memLp_two_iff_integrable_sq (hb.comp ((measurable_pi_apply t).comp measurable_snd)).aestronglyMeasurable).2 hBprod
  have hs := (ma.add (mb.const_mul δ)).integrable_sq
  rw [mimoSmoothedCrossLaw_eq_draw code H j δ hδ]
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) _ from
      (show Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) by fun_prop).aestronglyMeasurable)
    (show Measurable (fun z : (Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ) => fun t =>
      A z.1 t + δ • mimoCrossPackedMap H j (fun q => (mimoCrossUserNoiseQuadratures j (z.2 t) (q,false) : ℂ) +
        (mimoCrossUserNoiseQuadratures j (z.2 t) (q,true) : ℂ)*Complex.I)) by
          unfold A mimoPackCrossInputs mimoCrossUserNoiseQuadratures; fun_prop).aemeasurable).2
  simpa [Function.comp_def, b, X, W, U, smul_eq_mul] using hs

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoSmoothedCrossLaw_moments).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoSmoothedCrossLaw_moments depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
