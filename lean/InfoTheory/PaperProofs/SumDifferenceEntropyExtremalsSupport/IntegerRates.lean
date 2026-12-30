import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Letters
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Margin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open scoped Classical
variable {α β γ G : Type} [Fintype α] [Fintype β]

theorem full_rates_bdd {P : GroupPMF ℤ} (hp : P.HasFiniteSupport) (s : Bool) :
    BddAbove (fullRates P s) := by
  let A := (show P.support.Finite from hp).toFinset
  have hs : P.support ⊆ ((insert 0 A : Finset ℤ) : Set ℤ) :=
    fun x hx => Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr hx)
  exact ⟨_,full_bound (Finset.insert_nonempty _ _) hs s⟩

theorem integer_rates {P : GroupPMF ℤ} (hp : P.HasFiniteSupport) (s : Bool)
    (hd : 0 < increment s P) {V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    (hv : increment (!s) P < increment s P * V)
    (hw : fullCost P s < increment s P * W) : Achieves s V W := by
  obtain ⟨A,Q,rfl⟩ := represent_finite hp
  let e := fun i : A => (i:ℤ)
  have he : Function.Injective e := Subtype.val_injective
  obtain ⟨D,hD,b,hb,hb',hr⟩ := translate_letters e he
  refine achieve_margin hb hb' hD (hr s) (hr (!s)) (P := Q) hd ?_ ?_ ?_ ?_ hV hW hv hw
  · rw [← push_entropy Q he]
    exact increment_top _ (GroupPMF.hasFiniteEntropy_of_finite_support _ hp)
  · exact (letters_increment e he s Q).ge
  · exact (letters_increment e he (!s) Q).le
  intro U h₁ h₂
  rw [letters_entropy,← push_entropy Q he]
  exact le_csSup (full_rates_bdd hp s) ⟨_,push_couples Q e U h₁ h₂,rfl⟩

open Lean in
run_cmd do
  for n in #[``full_rates_bdd, ``integer_rates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
