import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Generation
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Gadget
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TighteningDistance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

lemma shift_poly {h : Space n} (hp : IsPolymatroid n h) :
    IsPolymatroid n (h + modular n) := by
  refine ⟨by simp [modular,hp.1],fun A B hab => ?_,fun A B => ?_⟩
  · exact add_le_add (hp.2.1 A B hab) (Nat.cast_le.mpr (card_le_card hab))
  · have he : ((A ∪ B).card:ℝ) + (A ∩ B).card = A.card + (B.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter A B
    simp only [Pi.add_apply,modular]
    linarith only [hp.2.2 A B,he]

lemma shift_gap {h : Space n} (hp : IsPolymatroid n h) {A B : Finset (Fin n)}
    (hs : A ⊂ B) : 1 ≤ (h + modular n) B - (h + modular n) A := by
  have h1 : (A.card:ℝ)+1 ≤ B.card := by exact_mod_cast card_lt_card hs
  simp only [Pi.add_apply,modular]
  linarith only [h1,hp.2.1 A B hs.1]

lemma shift_pos {h : Space n} (hp : IsPolymatroid n h) {A : Finset (Fin n)}
    (ha : A.Nonempty) : 1 ≤ (h + modular n) A := by
  simpa [(shift_poly hp).1] using shift_gap hp (empty_ssubset.mpr ha)

lemma shift_weights {h : Space n} (hp : IsPolymatroid n h) (l : Label n) :
    1 ≤ weight (h + modular n) l := by
  have ht (A : Part n) (ha : A.val ≠ univ) :=
    shift_gap hp (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ha⟩)
  cases l with
  | inl A => exact shift_pos hp A.property
  | inr x =>
    cases x with
    | v i => exact shift_pos hp (singleton_nonempty i)
    | e A => exact ht A.val A.property
    | w p => exact shift_pos hp p.val.1.property
    | prime p => exact ht p.val.1 (fun he => p.property (by rw [he];exact mem_univ _))
    | helper p =>
      apply shift_gap hp
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert_self ..),?_⟩
      intro he
      obtain ⟨i,hi⟩ := p.val.1.property
      have hmem := mem_insert_of_mem (b:=p.val.2) hi
      rw [← he,mem_singleton] at hmem
      exact p.property (hmem ▸ hi)

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.shift_poly, ``Gadget.shift_gap, ``Gadget.shift_pos, ``Gadget.shift_weights] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
