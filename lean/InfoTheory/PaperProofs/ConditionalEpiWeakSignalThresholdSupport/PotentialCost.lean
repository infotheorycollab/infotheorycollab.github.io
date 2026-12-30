import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialRatio
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CompareKL
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CenterSignal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

open Weak

variable (P : Measure E) [IsProbabilityMeasure P] (ε : ℝ)

theorem restore_signal (Q : Measure E) [IsProbabilityMeasure Q] :
    pairInfo (signal P Q ε) ≤ pairInfo (signal (center P) Q ε) := by
  let a := ∫ v, v ∂P
  let f (w : E) := w + a
  let g (z : E) := z + ε • a
  let k (w : E) := w - a
  have hf : Measurable f := measurable_id.add measurable_const
  have hg : Measurable g := measurable_id.add measurable_const
  have hk : Measurable k := measurable_id.sub measurable_const
  have hm : Measurable (Prod.map f g) := by fun_prop
  suffices signal P Q ε = (signal (center P) Q ε).map (Prod.map f g) by
    rw [this]
    exact process_pair _ hf hg
  have hp : Q.prod (center P) = (Q.prod P).map (Prod.map id k) := by
    simpa [center,k,a] using Measure.map_prod_map Q P measurable_id hk
  have hi : Measurable (Prod.map (id : E → E) k) := by fun_prop
  unfold signal
  rw [hp,Measure.map_map hm channel_meas,Measure.map_map (hm.comp channel_meas) hi]
  congr 1
  funext x
  simp [Function.comp,channel,f,g,k,smul_sub,← add_sub_assoc]

theorem Law.cost (h : Law V Q) {B : E × E → ℝ} (hi : Integrable B (Q.prod P))
    (hu : ∀ x, changeV V ε x ≤ B x) :
    Integrable (changeV V ε) (Q.prod P) ∧
    pairInfo (signal P Q ε) ≤ ENNReal.ofReal (∫ x, changeV V ε x ∂Q.prod P) := by
  let M := signal P Q ε
  let R := P.prod Q
  obtain ⟨ha,he⟩ := h.ratio P ε
  have hn : Integrable (fun x => -exp (-llr M R x)) M :=
    (Measure.integrable_toReal_rnDeriv.congr (exp_neg_llr ha).symm).neg
  have ht : Integrable (changeV V ε) (Q.prod P) := by
    refine integrable_of_le_of_le ?_ ?_ (Eventually.of_forall hu)
      (hn.comp_measurable (channel_meas (ε := ε))) hi
    · exact ((h.smooth.continuous.comp (continuous_fst.add (continuous_const.smul continuous_snd))).sub
        (h.smooth.continuous.comp continuous_fst)).aestronglyMeasurable
    filter_upwards [he] with x hx
    rw [← hx]
    exact neg_le.mp (by linarith [Real.add_one_le_exp (-llr M R (channel ε x))] :
      -llr M R (channel ε x) ≤ exp (-llr M R (channel ε x)))
  refine ⟨ht,?_⟩
  have hm := (measurable_llr M R).aestronglyMeasurable (μ := M)
  have hk : Integrable (llr M R) M :=
    (integrable_map_measure hm channel_meas.aemeasurable).mpr (ht.congr he.symm)
  have htq : (∫ x, llr (signal P Q ε) (P.prod Q) x ∂signal P Q ε) =
      ∫ x, changeV V ε x ∂Q.prod P :=
    (integral_map channel_meas.aemeasurable hm).trans (integral_congr_ae he)
  have hl := Ent.marginal_chain (signal P Q ε) Q
  rw [signal_fst,klDiv_of_ac_of_integrable ha hk,probReal_univ,probReal_univ,add_sub_cancel_right,
    htq] at hl
  rw [hl]
  exact le_add_self

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.restore_signal, ``Potential.Law.cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
