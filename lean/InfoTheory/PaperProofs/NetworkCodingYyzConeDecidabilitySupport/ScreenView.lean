import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenAddress
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Dag

abbrev width := CertRec.sources g + (active (net g)).card

theorem prim_width : Primrec width :=
  (Primrec.nat_add.comp prim_sources prim_count).of_eq fun g => by
    simp only [width,count_eq]

def sees (v j : ℕ) :=
  (j < CertRec.sources g ∧ source g j = v) ∨
    ∃ u < vertices g, live g u v ∧ slot g u v = j

lemma arc_live (a : Arc (net g)) : live g (tail (net g) a).val (tip (net g) a).val := by
  have h := (mem_filter.mp a.property).2
  exact ⟨h.1,of_decide_eq_true h.2⟩

def arc {u v : Fin (vertices g)} (h : live g u.val v.val) : Arc (net g) :=
  ⟨toLex (u,v),mem_filter.mpr ⟨mem_univ _,h.1,decide_eq_true h.2⟩⟩

lemma sees_iff (v : Fin (vertices g)) (j : idx (net g)) :
    sees g v.val j.val ↔ j ∈ view (net g) v := by
  constructor
  · rintro (⟨hj,h⟩|⟨u,hu,h,hs⟩)
    · let i : Fin (CertRec.sources g) := ⟨j.val,hj⟩
      have he : j = s (net g) i := Fin.ext rfl
      rw [he,sees_source]
      exact Fin.ext h
    · let a := arc g (u:=⟨u,hu⟩) (v:=v) h
      have he : j = e (net g) a := Fin.ext (hs.symm.trans (slot_eq g a))
      rw [he,sees_edge]
      rfl
  · rcases label_cases (net g) j with ⟨i,rfl⟩|⟨a,rfl⟩
    · rw [sees_source]
      rintro rfl
      exact .inl ⟨i.isLt,rfl⟩
    rw [sees_edge]
    rintro rfl
    exact .inr ⟨_,(tail (net g) a).isLt,arc_live g a,slot_eq g a⟩

lemma mem_bitset {n : ℕ} {P : ℕ → Prop} {i : Fin n} : i ∈ bitset n P ↔ P i.val := by
  simp [bitset]

lemma local_eq (v : Fin (vertices g)) :
    bitset (width g) (sees g v.val) = view (net g) v := by
  ext i
  exact mem_bitset.trans (sees_iff g v i)

lemma src_eq : bitset (width g) (fun i => i < CertRec.sources g) = (system (net g)).src := by
  ext j
  rw [mem_bitset]
  constructor
  · intro hj
    exact mem_image.mpr ⟨⟨j.val,hj⟩,mem_univ _,Fin.ext rfl⟩
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.isLt

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prim_width, ``Screening.arc_live, ``Screening.sees_iff, ``Screening.local_eq, ``Screening.src_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
