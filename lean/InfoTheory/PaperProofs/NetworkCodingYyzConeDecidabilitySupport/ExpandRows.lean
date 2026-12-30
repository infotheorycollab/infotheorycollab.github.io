import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Fragments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Expansion
variable {Z : Type} [DecidableEq Z] (w : Z → ℕ)

variable (u : Finset Z → ℝ)
theorem exact_rows (hu : Poly u) (hw : ∀ z, 0 < w z)
    (hc : ∀ z, u {z} ≤ w z) (A : Finset Z) : rank w u (rows w A) = u A := by
  apply le_antisymm
  · unfold rank
    refine (CertLP.cap_le (collapsed w u) (fun _ => 1) (Subset.refl (rows w A))).trans ?_
    simp [collapsed,image_rows w hw,CertLP.mass]
  obtain ⟨T,hT,he⟩ := CertLP.cap_choice (collapsed w u) (fun _ => 1) (rows w A)
  let B := T.image Sigma.fst
  have hb : B ⊆ A := by
    rw [← image_rows w hw A]
    exact image_subset_image hT
  have h' : rows w (A \ B) ⊆ rows w A \ T := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ((mem_rows ..).mp hx)
    exact mem_sdiff.mpr ⟨(mem_rows ..).mpr ha,fun h => hb (mem_image_of_mem _ h)⟩
  have hc' := card_le_card h'
  rw [card_rows] at hc'
  have hd := CertLP.deficit (w:=fun z => (w z:ℝ)) hu hb (fun z _ => hc z)
  unfold rank
  rw [he]
  apply hd.trans
  apply add_le_add le_rfl
  simpa [CertLP.mass] using (Nat.cast_le (α:=ℝ)).mpr hc'

theorem atom_one (hu : Poly u) (hw : ∀ z, 0 < w z)
    (hc : ∀ z, u {z} = w z) (x : Atom w) : rank w u {x} = 1 := by
  apply le_antisymm (unit_cap w u hu x)
  obtain ⟨T,ht,he⟩ := CertLP.cap_choice (collapsed w u) (fun _ => 1) {x}
  unfold rank
  rw [he]
  rcases eq_empty_or_nonempty T with he|hn
  · simp [he,collapsed,CertLP.mass,hu.empty_eq_zero]
  have he : T = {x} := by
    obtain ⟨y,hy⟩ := hn
    exact Subset.antisymm ht (singleton_subset_iff.mpr (mem_singleton.mp (ht hy) ▸ hy))
  rw [he]
  simpa [collapsed,hc,CertLP.mass] using (show 1 ≤ w x.1 from hw x.1)

end Expansion

open Lean in
run_cmd do
  for n in #[``Expansion.exact_rows, ``Expansion.atom_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
