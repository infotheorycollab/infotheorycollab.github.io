import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EffectiveProjection
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 1600000

theorem physicalCrossOutputLaw_congr {K M N L n : ℕ} (u w : ℕ → ℕ)
    (H H' : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (ε : ℝ) (ν : Fin K → Measure (Fin n → Fin M → ℂ))
    (h : ∀ i, i ≠ j → H j i = H' j i) :
    physicalCrossOutputLaw u w H Φ j ε ν = physicalCrossOutputLaw u w H' Φ j ε ν := by
  unfold physicalCrossOutputLaw
  congr 1
  funext x
  congr 1
  funext t s
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h i i.property]

theorem splitChannel_mimoChannelLinear_cross {K M N : ℕ}
    (Hc : CrossArray K M N) (Hd : DirectArray K M N) (j i : Fin K) (hi : i ≠ j) :
    mimoChannelLinear ((splitChannel K M N).symm (Hc,Hd)) j i = crossMaps Hc j i := by
  unfold mimoChannelLinear crossMaps
  rw [dif_pos hi.symm]
  congr 1
  ext a b
  exact splitChannel_cross Hc Hd j i hi a b

theorem physicalCrossOutputLaw_splitChannel {K M N L n : ℕ} (u w : ℕ → ℕ)
    (Hc : CrossArray K M N) (Hd : DirectArray K M N)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (ε : ℝ) (ν : Fin K → Measure (Fin n → Fin M → ℂ)) :
    physicalCrossOutputLaw u w (fun j i => mimoChannelLinear ((splitChannel K M N).symm (Hc,Hd)) j i) Φ j ε ν =
      physicalCrossOutputLaw u w (crossMaps Hc) Φ j ε ν := by
  apply physicalCrossOutputLaw_congr
  intro i hi
  exact splitChannel_mimoChannelLinear_cross Hc Hd j i hi

open Lean in
run_cmd do
  for decl in #[``physicalCrossOutputLaw_congr, ``splitChannel_mimoChannelLinear_cross,
      ``physicalCrossOutputLaw_splitChannel] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
