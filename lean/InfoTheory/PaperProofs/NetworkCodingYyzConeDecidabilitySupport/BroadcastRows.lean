import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BroadcastAtoms
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag Expansion
namespace IC
variable {n : ℕ} (I : IC n)

def allMessages := (univ : Finset (Fin n)).image (Sum.inl (β:=Unit))

lemma source_atoms : (system (I.dag 1)).src.biUnion I.atoms = rows I.cost (allMessages (n:=n)) := by
  ext z
  rw [mem_rows,mem_biUnion]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨i,k⟩,rfl⟩ := I.frag.surjective j
    rw [I.atoms_source,mem_singleton] at hz
    subst z
    exact mem_image_of_mem _ (mem_univ i)
  · rcases z with ⟨l,k⟩
    intro hl
    change l ∈ allMessages (n:=n) at hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨_,source_label _ (I.frag ⟨i,k⟩),by rw [I.atoms_source i k];exact mem_singleton_self _⟩

lemma hub_atoms : rows I.cost (allMessages (n:=n)) ⊆ I.seen (I.hub 1) := by
  rintro ⟨l,k⟩ hk
  rw [mem_rows] at hk
  change l ∈ allMessages (n:=n) at hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  let j := Fin.cast (Nat.mul_one (I.w i)).symm k
  exact I.from_link (.feed i j) (mem_singleton_self _)

lemma sink_atoms (p : I.demands) :
    rows I.cost (insert (.inr ()) (p.val.2.image Sum.inl)) ⊆ I.seen (I.sink 1 p) := by
  rintro ⟨l,k⟩ hk
  rw [mem_rows] at hk
  change l ∈ insert (.inr ()) (p.val.2.image Sum.inl) at hk
  rcases mem_insert.mp hk with rfl|h
  · exact I.from_link (.fan k p) (mem_singleton_self _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  let j := Fin.cast (Nat.mul_one (I.w i)).symm k
  exact I.from_link (.deliver i p j hi) (mem_singleton_self _)

set_option maxHeartbeats 1200000 in
lemma copy_atoms {u v} (a : I.Link 1 u v) :
    I.pairAtoms u v ⊆ I.seen u ∨ ∃ j, u = I.hub 1 ∧ v = I.bus 1 j := by
  cases a with
  | source i k => exact .inl (singleton_subset_iff.mpr (I.at_origin i _))
  | feed i k =>
    left
    simpa only [origin,relay,pairAtoms,hub,bus,sink] using I.from_link (.source i k)
  | side i p k hi => exact .inl (singleton_subset_iff.mpr (I.at_origin i _))
  | deliver i p k hi =>
    left
    simpa only [origin,relay,pairAtoms,hub,bus,sink] using I.from_link (.side i p k hi)
  | encode j => exact .inr ⟨j,rfl,rfl⟩
  | fan j p =>
    left
    simpa only [origin,relay,pairAtoms,hub,bus,sink] using I.from_link (.encode j)

end IC

open Lean in
run_cmd do
  for n in #[``IC.source_atoms, ``IC.hub_atoms, ``IC.sink_atoms, ``IC.copy_atoms] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
