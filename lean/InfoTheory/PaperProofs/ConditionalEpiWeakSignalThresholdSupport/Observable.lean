import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Separated
import Mathlib.MeasureTheory.Measure.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology


open Set
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def pairInfo (P : Measure (X × Y)) := klDiv P (P.fst.prod P.snd)

theorem rectangle (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    (μ.prod ν).real (A ×ˢ B) = μ.real A * ν.real B := by
  simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]

theorem observable (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ᵐ x ∂P, x.1 ∈ A ↔ x.2 ∈ B)
    {q : ℝ} (hq : 0 < q) (hep : P.fst.real A = q) :
    ENNReal.ofReal (q * log q⁻¹) ≤ pairInfo P := by
  have he : P.real (Prod.fst ⁻¹' A) = q := by
    simpa only [measureReal_def,Measure.fst_apply ha] using hep
  have hf : P.snd.real B = q := by
    rw [← he]
    have he' : P.snd.real B = P.real (Prod.snd ⁻¹' B) := by
      rw [measureReal_def,Measure.snd_apply hb]; rfl
    rw [he']
    apply measureReal_congr
    filter_upwards [h] with x hx using hx.symm
  let D := A ×ˢ Bᶜ ∪ Aᶜ ×ˢ B
  have hd : Disjoint (A ×ˢ B) D := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,b⟩ (⟨_,nb⟩|⟨na,_⟩)
    · exact nb b
    exact na a
  have hu : Disjoint (A ×ˢ Bᶜ) (Aᶜ ×ˢ B) := by
    exact Set.disjoint_left.mpr fun _ hx hy => hy.1 hx.1
  refine separation_test hq (ha.prod hb) ((ha.prod hb.compl).union (ha.compl.prod hb))
    hd ?_ ?_ ?_ ?_
  · rw [← he]
    apply measureReal_congr
    filter_upwards [h] with x hx using
      ⟨fun ha => ha.1,fun ha => ⟨ha,hx.mp ha⟩⟩
  · have hnull : D =ᵐ[P] (∅ : Set (X × Y)) := by
      filter_upwards [h] with x hx
      exact ⟨fun h => h.elim (fun y => y.2 (hx.mp y.1)) (fun y => y.1 (hx.mpr y.2)),False.elim⟩
    rw [measureReal_congr hnull,measureReal_empty]
  · rw [rectangle,hep,hf]
  rw [measureReal_union hu (ha.compl.prod hb),rectangle,rectangle,measureReal_compl hb,
    measureReal_compl ha,hep,hf,probReal_univ,probReal_univ]
  ring

open Lean in
run_cmd do
  for n in #[``pairInfo, ``rectangle, ``observable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
