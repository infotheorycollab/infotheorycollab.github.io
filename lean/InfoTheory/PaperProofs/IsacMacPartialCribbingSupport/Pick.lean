import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Risk
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode
open scoped Classical
namespace Packing
variable {W J K : Type}

def pick (fallback : W) (test : W → Prop) :=
  if h : ∃ w, test w then h.choose else fallback

theorem pick_ok (fallback : W) (test : W → Prop) (w : W)
    (yes : test w) (unique : ∀ z, test z → z = w) :
    pick fallback test = w := by
  have h : ∃ z, test z := ⟨w,yes⟩
  rw [pick,dite_eq_left h]
  exact unique _ h.choose_spec

theorem fault_le {P Q : Prop} (h : Q → P) : fault P ≤ fault Q := by
  by_cases hp : P
  · rw [fault,ite_eq_left hp]
    exact fault_nonneg _
  · simp [fault,hp,mt h hp]

theorem fault_and (P Q : Prop) : fault (P ∧ Q) ≤ fault P + fault Q := by
  by_cases h : P <;> by_cases g : Q <;> simp [fault,h,g]

theorem fault_all [Fintype W] (Q : W → Prop) :
    fault (∀ w, Q w) ≤ ∑ w, fault (Q w) := by
  by_cases h : ∀ w, Q w
  · rw [fault,ite_eq_left h]
    exact sum_nonneg fun _ _ => fault_nonneg _
  · obtain ⟨w,hw⟩ := not_forall.mp h
    have he := single_le_sum (f:=fun i => fault (Q i)) (fun _ _ => fault_nonneg _)
      (mem_univ w)
    simpa only [fault,ite_eq_right h,ite_eq_right hw] using he

theorem fault_pick [Fintype W] (fallback w : W) (test : W → Prop) :
    fault (pick fallback test = w) ≤
      fault (test w) + ∑ z, fault (z ≠ w → ¬test z) := by
  refine (fault_le (Q:=test w ∧ ∀ z, z ≠ w → ¬test z) ?_).trans
    ((fault_and _ _).trans (add_le_add le_rfl (fault_all _)))
  exact fun h => pick_ok _ _ _ h.1 fun z hz => Classical.byContradiction fun e => h.2 z e hz
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.pick, ``Packing.pick_ok, ``Packing.fault_le, ``Packing.fault_and, ``Packing.fault_all, ``Packing.fault_pick] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
