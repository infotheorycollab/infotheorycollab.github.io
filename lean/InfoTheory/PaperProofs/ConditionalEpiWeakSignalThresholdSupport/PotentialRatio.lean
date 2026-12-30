import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Shear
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

theorem Law.reference (h : Law V Q) :
    Q ≪ volume ∧ volume ≪ Q ∧ llr volume Q =ᵐ[volume] V := by
  have ha : Q ≪ volume := by rw [h.density]; exact withDensity_absolutelyContinuous _ _
  have hb : volume ≪ Q := by
    intro s hs
    rw [h.density,withDensity_apply_eq_zero h.meas] at hs
    simpa [dens,Real.exp_pos] using hs
  refine ⟨ha,hb,?_⟩
  have hd : Q.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (dens V x) := by
    rw [h.density]
    exact Measure.rnDeriv_withDensity volume h.meas
  filter_upwards [neg_llr hb,hd] with x hx he
  change -llr volume Q x = llr Q volume x at hx
  rw [neg_eq_iff_eq_neg.mp hx]
  simp [llr_def,he,dens,ENNReal.toReal_ofReal (exp_pos _).le]

def changeV (V : E → ℝ) (ε : ℝ) (x : E × E) := V (x.1 + ε • x.2) - V x.1

theorem Law.ratio (h : Law V Q) (P : Measure E) [IsProbabilityMeasure P] (ε : ℝ) :
    signal P Q ε ≪ P.prod Q ∧
    (fun x => llr (signal P Q ε) (P.prod Q) (channel ε x)) =ᵐ[Q.prod P] changeV V ε := by
  obtain ⟨ha,hb,ht⟩ := h.reference
  obtain ⟨hj,he⟩ := Ent.shear_log P ε ha
  have hp : P.prod volume ≪ P.prod Q := Measure.AbsolutelyContinuous.rfl.prod hb
  have hr : llr (P.prod volume) (P.prod Q) =ᵐ[P.prod volume] fun x => V x.2 :=
    EventuallyEq.trans (hp.ae_le (Ent.log_right P hb))
      (Measure.quasiMeasurePreserving_snd.ae ht)
  have hl : llr Q volume =ᵐ[Q] fun x => -V x := by
    filter_upwards [ha.ae_le (neg_llr hb),ha.ae_le ht] with x hx hy
    exact hx.symm.trans (congrArg Neg.neg hy)
  have hm : ∀ᵐ x ∂Q.prod P, llr (signal P Q ε) (P.prod Q) (channel ε x) =
      llr (signal P Q ε) (P.prod volume) (channel ε x) + V (channel ε x).2 := by
    have heq : ∀ᵐ y ∂signal P Q ε, llr (signal P Q ε) (P.prod Q) y =
        llr (signal P Q ε) (P.prod volume) y + V y.2 := by
      filter_upwards [Ent.log_chain hj hp,hj.ae_le hr] with x hx hy
      rw [hx,hy]
    exact ae_of_ae_map (channel_meas (ε := ε)).aemeasurable heq
  refine ⟨hj.trans hp,?_⟩
  filter_upwards [hm,he,Measure.quasiMeasurePreserving_fst.ae hl] with x hx hy hz
  rw [hx,hy,hz]
  exact (sub_eq_neg_add _ _).symm

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.reference, ``Potential.Law.ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
