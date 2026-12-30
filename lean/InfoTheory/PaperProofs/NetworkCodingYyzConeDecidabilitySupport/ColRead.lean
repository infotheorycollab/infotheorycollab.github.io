import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColInput
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Readable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag
variable {h : Sites w → ℝ}

def model : Signals n (K w + (Dag.active (dag w)).card) :=
  ⟨sourcesOf w,received w⟩

lemma determined_by (A B : Sites w) (hp : IsPolymatroid _ h)
    (ha : ∀ z ∈ A, h (insert z B) = h B) : extra h A B = 0 := by
  rw [extra,union_comm,add_determined hp B A ha,sub_self]

lemma port_rule (hp : IsPolymatroid _ h) (ht : (system (dag w)).deterministic h)
    (p : Port n) :
    extra h (observed w p) ((model w).obs (need p)) = 0 := by
  apply determined_by w _ _ hp
  intro z hz
  obtain ⟨l,k,hl,rfl⟩ := port_input w p hz
  have hh : received w l ⊆ (model w).obs (need p) :=
    fun _ hi => mem_biUnion.mpr ⟨l,hl,hi⟩
  exact enlarge hp hh (path_rule w hp ht (branch w l p k) hl)

lemma encode (hp : IsPolymatroid _ h) (ht : (system (dag w)).deterministic h)
    (j : Sig n) :
    extra h (received w (sig j)) ((model w).obs (Gadget.inputs j)) = 0 := by
  have he : extra h (received w (sig j)) (observed w (.inl j)) = 0 := by
    apply determined_by w _ _ hp
    intro z hz
    obtain ⟨k,rfl⟩ := stored_input w (sig j) hz
    exact path_rule w hp ht (trunk w (sig j) k) trivial
  exact le_antisymm ((extra_data hp (port_rule w hp ht (.inl j))).trans_eq he)
    (extra_nonneg hp _ _)

lemma read_source (hp : IsPolymatroid _ h) (hd : (system (dag w)).decoded h)
    (A : Part n) (v : Node w) (ha : ∀ k, Ask w v ⟨A,k⟩) :
    extra h (sourcesOf w A) (localView w v) = 0 := by
  apply determined_by w _ _ hp
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  have hi := (dem w _ _).mpr (ha k)
  exact hd (s (dag w) (frag w ⟨A,k⟩),localView w v)
    (mem_image.mpr ⟨(number w v,frag w ⟨A,k⟩),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

lemma decode (hp : IsPolymatroid _ h) (ht : (system (dag w)).deterministic h)
    (hd : (system (dag w)).decoded h) (p : Sink n) :
    extra h (sourcesOf w (target p)) ((model w).obs (side p)) = 0 := by
  have he := read_source w hp hd (target p) (gate w (.inr p)) (Ask.sink p)
  exact le_antisymm ((extra_data hp (port_rule w hp ht (.inr p))).trans_eq he)
    (extra_nonneg hp _ _)

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.determined_by, ``Gadget.Col.port_rule, ``Gadget.Col.encode, ``Gadget.Col.read_source, ``Gadget.Col.decode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
