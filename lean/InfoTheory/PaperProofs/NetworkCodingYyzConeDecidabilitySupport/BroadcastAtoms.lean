import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BroadcastCut
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Pulled
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag Expansion
namespace IC
variable {n : ℕ} (I : IC n)

def cost : Fin n ⊕ Unit → ℕ := Sum.elim I.w (fun _ => I.bc)
lemma cost_pos (i) : 0 < I.cost i := by
  cases i with
  | inl j => exact I.pos j
  | inr => exact I.hbc

def message (i : Fin n) (j : Fin (I.w i)) : Atom I.cost := ⟨.inl i,j⟩
def publicAtom (j : Fin I.bc) : Atom I.cost := ⟨.inr (),j⟩
def relayAtom (a : I.Relay 1) : Atom I.cost :=
  I.message a.1 (Fin.cast (Nat.mul_one _) a.2.2)

def pairAtoms : I.Node 1 → I.Node 1 → Finset (Atom I.cost)
  | .inl _, .inr (.inl z) => {I.relayAtom z}
  | .inr (.inl z), _ => {I.relayAtom z}
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inl j))) => {I.publicAtom j}
  | .inr (.inr (.inr (.inl j))), _ => {I.publicAtom j}
  | _, _ => ∅

def atoms (x : idx (I.dag 1)) : Finset (Atom I.cost) :=
  match (label (I.dag 1)).symm x with
  | .inl i => {I.message (I.frag.symm i).1 (I.frag.symm i).2}
  | .inr a => I.pairAtoms ((I.number 1).symm (tail (I.dag 1) a))
      ((I.number 1).symm (tip (I.dag 1) a))

lemma atoms_source (i) (k : Fin (I.w i)) :
    I.atoms (s (I.dag 1) (I.frag ⟨i,k⟩)) = {I.message i k} := by
  simp [atoms,s]
  exact congrArg (fun z : I.Fragment => I.message z.1 z.2) (I.frag.symm_apply_apply ⟨i,k⟩)

lemma atoms_arc {u v} (ha : I.Link 1 u v) :
    I.atoms (e (I.dag 1) (I.arc 1 ha)) = I.pairAtoms u v := by
  simp [atoms,e,arc,tail,tip]

lemma arc_form {i} (hi : i ∈ (system (I.dag 1)).edges) :
    ∃ u v, ∃ a : I.Link 1 u v, i = e (I.dag 1) (I.arc 1 a) := by
  rcases label_cases (I.dag 1) i with ⟨j,rfl⟩|⟨a,rfl⟩
  · exact (mem_compl.mp hi (source_label _ _)).elim
  obtain ⟨u,hu⟩ := (I.number 1).surjective (tail (I.dag 1) a)
  obtain ⟨v,hv⟩ := (I.number 1).surjective (tip (I.dag 1) a)
  have he : (I.dag 1).adj (tail (I.dag 1) a) (tip (I.dag 1) a) = true :=
    (mem_filter.mp a.property).2.2
  rw [← hu,← hv,I.adj] at he
  refine ⟨u,v,he,congrArg (e (I.dag 1)) (Subtype.ext ?_)⟩
  exact ofLex.injective (Prod.ext hu.symm hv.symm)

lemma atom_single (i : idx (I.dag 1)) : ∃ z, I.atoms i = {z} := by
  by_cases hi : i ∈ (system (I.dag 1)).src
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨x,y⟩,rfl⟩ := I.frag.surjective j
    exact ⟨_,I.atoms_source x y⟩
  obtain ⟨u,v,a,rfl⟩ := I.arc_form (mem_compl.mpr hi)
  rw [I.atoms_arc]
  cases a <;> exact ⟨_,rfl⟩

def seen (u : I.Node 1) := (view (I.dag 1) (I.number 1 u)).biUnion I.atoms

lemma from_link {u v} (a : I.Link 1 u v) : I.pairAtoms u v ⊆ I.seen v := by
  intro x hx
  exact mem_biUnion.mpr ⟨e (I.dag 1) (I.arc 1 a),(sees_edge _ _ _).mpr rfl,
    by rw [I.atoms_arc];exact hx⟩

lemma at_origin (i) (j : Fin (I.w i)) : I.message i j ∈ I.seen (I.origin 1 i) := by
  refine mem_biUnion.mpr ⟨s (I.dag 1) (I.frag ⟨i,j⟩),(sees_source _ _ _).mpr (I.src 1 _),?_⟩
  rw [I.atoms_source]
  exact mem_singleton_self _

end IC

open Lean in
run_cmd do
  for n in #[``IC.cost_pos, ``IC.atoms_source, ``IC.atoms_arc, ``IC.arc_form, ``IC.atom_single, ``IC.from_link, ``IC.at_origin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
