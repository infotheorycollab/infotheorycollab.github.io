import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Race
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode
open scoped Classical
namespace Packing
variable {A I J K : Type}
abbrev Candidates (I J K : Type) := I × J × K

def ballot (fallback : Candidates I J K)
    (p q s t : Candidates I J K → A → Prop) (a : A) :=
  pick fallback fun z => p z a ∧ q z a ∧ s z a ∧ t z a

def rivals (w : Candidates I J K) (p q s t : Candidates I J K → A → Prop) (a : A) :=
  win (p w) (fun j => j ≠ w.2.1) (fun j => p (w.1,j,w.2.2)) a ∧
  win (q w) (fun k => k ≠ w.2.2) (fun k => q (w.1,w.2.1,k)) a ∧
  win (s w) (fun v : J × K => v.1 ≠ w.2.1 ∧ v.2 ≠ w.2.2) (fun v => s (w.1,v)) a ∧
  win (t w) (fun z => z.1 ≠ w.1) t a

theorem ballot_ok (fallback w : Candidates I J K) (p q s t : Candidates I J K → A → Prop)
    (a : A) (h : rivals w p q s t a) :
    ballot fallback p q s t a = w := by
  rcases w with ⟨i,j,k⟩
  obtain ⟨⟨hp,hj⟩,⟨hq,hk⟩,⟨hs,hjk⟩,ht,hi⟩ := h
  refine pick_ok _ _ _ ⟨hp,hq,hs,ht⟩ ?_
  rintro ⟨u,v,z⟩ ⟨e,f,g,h⟩
  by_cases h₀ : u = i
  · subst u
    by_cases h₁ : v = j
    · subst v
      by_cases h₂ : z = k
      · rw [h₂]
      exact (hk z h₂ f).elim
    by_cases h₂ : z = k
    · subst z
      exact (hj v h₁ e).elim
    exact (hjk (v,z) ⟨h₁,h₂⟩ g).elim
  exact (hi (u,v,z) h₀ h).elim
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.ballot, ``Packing.rivals, ``Packing.ballot_ok] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
