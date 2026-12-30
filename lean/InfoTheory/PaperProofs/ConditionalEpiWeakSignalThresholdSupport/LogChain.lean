import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology


namespace Ent
variable {Ω : Type*} [MeasurableSpace Ω] {P Q V : Measure Ω}
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite V]

theorem log_chain (ha : P ≪ V) (hb : V ≪ Q) :
    llr P Q =ᵐ[P] fun x => llr P V x + llr V Q x := by
  filter_upwards [(ha.trans hb).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := Q) ha),
    exp_llr_of_ac P V ha,ha.ae_le (exp_llr_of_ac V Q hb),exp_llr_of_ac P Q (ha.trans hb)]
    with x hx hy hz ht
  apply Real.exp_injective
  rw [Real.exp_add]
  change exp (llr P V x) = _ at hy
  change exp (llr V Q x) = _ at hz
  change exp (llr P Q x) = _ at ht
  rw [hy,hz,ht,← hx,Pi.mul_apply,ENNReal.toReal_mul]

theorem log_right (P : Measure Ω) [SigmaFinite P] (ha : Q ≪ V) :
    llr (P.prod Q) (P.prod V) =ᵐ[P.prod V] fun x => llr Q V x.2 := by
  have he : (fun x : Ω × Ω => Q.rnDeriv V x.2) =ᵐ[P.prod V] (P.prod Q).rnDeriv (P.prod V) := by
    apply Measure.eq_rnDeriv (by fun_prop)
      Measure.MutuallySingular.zero_left
    rw [zero_add,← prod_withDensity_right (Measure.measurable_rnDeriv Q V),
      Measure.withDensity_rnDeriv_eq _ _ ha]
  filter_upwards [he] with x hx
  simp only [llr_def,← hx]

theorem log_left (P : Measure Ω) [SigmaFinite P] (ha : Q ≪ V) :
    llr (Q.prod P) (V.prod P) =ᵐ[V.prod P] fun x => llr Q V x.1 := by
  have he : (fun x : Ω × Ω => Q.rnDeriv V x.1) =ᵐ[V.prod P] (Q.prod P).rnDeriv (V.prod P) := by
    apply Measure.eq_rnDeriv (by fun_prop)
      Measure.MutuallySingular.zero_left
    rw [zero_add,← prod_withDensity_left (Measure.measurable_rnDeriv Q V),
      Measure.withDensity_rnDeriv_eq _ _ ha]
  filter_upwards [he] with x hx
  simp only [llr_def,← hx]

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.log_chain, ``Ent.log_right, ``Ent.log_left] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
