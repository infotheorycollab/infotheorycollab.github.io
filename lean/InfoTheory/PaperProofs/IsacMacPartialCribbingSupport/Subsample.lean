import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Thinning
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Thinning
variable {A : Type} (f : Fin 3 → A → ℝ) (S : Finset A)

theorem select (S : Finset A) {k : ℕ} {C : ℝ} (hk : 0 < k) (hs : k ≤ S.card)
    (hb : ∀ x ∈ S, ∑ j, (f j x)^2 ≤ C) (he : energy f S ≤ S.card * C) :
    ∃ T ⊆ S, T.card = k ∧ energy f T ≤ k * C := by
  by_cases h : S.card = k
  · exact ⟨S,Subset.rfl,h,by simpa [h] using he⟩
  obtain ⟨x,hx,ht⟩ := step f S (by omega) hb he
  have hc := card_erase_of_mem hx
  obtain ⟨T,hu,hv,hw⟩ := select (S.erase x) hk (by omega)
    (fun a ha => hb a (mem_of_mem_erase ha)) ht
  exact ⟨T,hu.trans (erase_subset _ _),hv,hw⟩
termination_by S.card
decreasing_by omega

def avg (s : Finset A) (g : A → ℝ) := (∑ x ∈ s, g x) / s.card

theorem avg_bounds {g : A → ℝ} {B : ℝ} (h : ∀ x ∈ S, g x ∈ Set.Icc 0 B) (hs : S.Nonempty) :
    avg S g ∈ Set.Icc 0 B := by
  · have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    refine ⟨div_nonneg (sum_nonneg fun x hx => (h x hx).1) hp.le,?_⟩
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using (sum_le_sum (s:=S) fun x hx => (h x hx).2)
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.select, ``Thinning.avg, ``Thinning.avg_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
