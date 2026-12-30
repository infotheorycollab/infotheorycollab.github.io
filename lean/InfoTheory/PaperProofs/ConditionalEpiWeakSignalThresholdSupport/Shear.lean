import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LogChain
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ShiftL1
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak
variable [V.IsAddHaarMeasure] {ε : ℝ}

theorem shear_preserves (P V : Measure E) [IsProbabilityMeasure P] [V.IsAddHaarMeasure]
    (ε : ℝ) : (V.prod P).map (channel ε) = P.prod V := by
  have h : MeasurePreserving (fun x : E × E => (x.1,x.2 + ε • x.1)) (P.prod V) (P.prod V) :=
    MeasurePreserving.skew_product (g := fun x y => y + ε • x) (MeasurePreserving.id P)
      (by fun_prop) (Eventually.of_forall fun x => map_add_right_eq_self V (ε • x))
  exact (h.comp Measure.measurePreserving_swap).map_eq

theorem shear_embedding (ε : ℝ) : MeasurableEmbedding (channel ε : E × E → E × E) := by
  let e : (E × E) ≃ᵐ (E × E) := {
    toFun := channel ε
    invFun := fun x => (x.2 - ε • x.1,x.1)
    left_inv := by intro x; simp [channel]
    right_inv := by intro x; simp [channel]
    measurable_toFun := channel_meas
    measurable_invFun := show Measurable (fun x : E × E => (x.2 - ε • x.1,x.1)) by fun_prop }
  exact e.measurableEmbedding

theorem shear_log (P : Measure E) [IsProbabilityMeasure P] (ε : ℝ) (ha : Q ≪ V) :
    signal P Q ε ≪ P.prod V ∧
    (fun x => llr (signal P Q ε) (P.prod V) (channel ε x)) =ᵐ[Q.prod P]
      fun x => llr Q V x.1 := by
  have hp : Q.prod P ≪ V.prod P := ha.prod Measure.AbsolutelyContinuous.rfl
  have h := hp.map (channel_meas (ε := ε))
  have he := (shear_embedding (E := E) ε).rnDeriv_map (Q.prod P) (V.prod P)
  rw [shear_preserves P V ε] at h he
  refine ⟨h,hp.ae_le ?_⟩
  filter_upwards [he,log_left P ha] with x hx hy
  rw [← hy]
  simp only [signal,llr_def,hx]

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.shear_preserves, ``Ent.shear_embedding, ``Ent.shear_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
