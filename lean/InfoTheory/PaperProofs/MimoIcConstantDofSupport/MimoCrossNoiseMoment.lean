import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoInterferenceMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoCrossUserNoiseStandard {K M : ℕ} (j : Fin K) (z : Fin K → TinNoiseIndex K M → ℝ) :
    Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) → ℝ :=
  fun q => Real.sqrt 2 * mimoCrossUserNoiseQuadratures j z
    ((Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)).symm q)

theorem mimoCrossUserNoiseStandard_law {K M : ℕ} (j : Fin K) :
    (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)).map (mimoCrossUserNoiseStandard j) =
      Measure.pi (fun _ : Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) => gaussianReal 0 1) := by
  let g : (Fin (mimoCrossPackedCount K M j) × Bool → ℝ) → _ := fun x q =>
    Real.sqrt 2 * x ((Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)).symm q)
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable (mimoCrossUserNoiseQuadratures (M := M) j) := by unfold mimoCrossUserNoiseQuadratures; fun_prop
  have hh : Measurable (mimoCrossNoiseQuadratures (M := M) j) := by unfold mimoCrossNoiseQuadratures; fun_prop
  change (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)).map (g ∘ mimoCrossUserNoiseQuadratures j) = _
  rw [← Measure.map_map hg hf, mimoCrossUserNoiseQuadratures_law, ← mimoCrossNoiseQuadratures_law (M := M) j,
    Measure.map_map hg hh]
  exact mimoCrossNoiseStandard_law j

theorem mimoCrossUserNoiseMatrix_apply {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (z : Fin K → TinNoiseIndex K M → ℝ) (i : Fin (mimoQuadratureCount N)) :
    (∑ q, mimoCrossUserNoiseStandard j z q * physicalNoiseMatrix (mimoCrossPackedMap H j) i q) =
      Real.sqrt 2 * mimoCrossPackedMap H j (fun b =>
        (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
          (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) i := by
  rw [projected_realification_apply (mimoCrossPackedMap H j) (mimoCrossUserNoiseQuadratures j z) i, Finset.mul_sum]
  let e := Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u hu
  simp [mimoCrossUserNoiseStandard, physicalNoiseMatrix, e, mul_assoc, mul_comm, mul_left_comm]

theorem mimoCrossUserNoise_coordinate_sq {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (i : Fin (mimoQuadratureCount N)) :
    Integrable (fun z : Fin K → TinNoiseIndex K M → ℝ =>
      (mimoCrossPackedMap H j (fun b => (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
        (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) i)^2)
      (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)) := by
  let U := Measure.pi (fun _ : Fin K => tinNoiseLaw K M)
  let L := Matrix.toLin' (physicalNoiseMatrix (mimoCrossPackedMap H j))
  have hf : Measurable (mimoCrossUserNoiseStandard (M := M) j) := by
    unfold mimoCrossUserNoiseStandard mimoCrossUserNoiseQuadratures
    fun_prop
  have hL : Measurable (fun x : Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) → ℝ =>
      (L x i)^2) := by fun_prop
  have hi := vectorGaussian_linear_coordinate_sq_integrable (n := Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) 1 L i
  change Integrable _ (Measure.pi (fun _ : Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) => gaussianReal 0 1)) at hi
  rw [← mimoCrossUserNoiseStandard_law j] at hi
  have hi' := (integrable_map_measure hL.aestronglyMeasurable hf.aemeasurable).1 hi
  have hs : Integrable (fun z : Fin K → TinNoiseIndex K M → ℝ =>
      (Real.sqrt 2 * mimoCrossPackedMap H j (fun b =>
        (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
          (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) i)^2) U := by
    convert hi' using 1
    funext z
    dsimp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [← mimoCrossUserNoiseMatrix_apply H j z i]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hhalf := hs.const_mul (1/2 : ℝ)
  convert hhalf using 1
  funext z
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sq_nonneg (mimoCrossPackedMap H j (fun b =>
    (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
      (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) i)]

open Lean in
run_cmd do
  for decl in #[``mimoCrossUserNoiseStandard_law, ``mimoCrossUserNoiseMatrix_apply, ``mimoCrossUserNoise_coordinate_sq] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
