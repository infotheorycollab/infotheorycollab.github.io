import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColBound
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Pulled
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag Expansion
def tag (a : Wire w) : Atom w := ⟨a.1,a.2.2⟩
def pairTags : Node w → Node w → Finset (Atom w)
  | .inr (.inr (.inr a)), _ => {tag w a}
  | _, .inr (.inr (.inr a)) => {tag w a}
  | _, _ => ∅

def color (z : idx (dag w)) : Finset (Atom w) :=
  match (label (dag w)).symm z with
  | .inl i => {⟨src ((frag w).symm i).1,((frag w).symm i).2⟩}
  | .inr a => pairTags w ((number w).symm (tail (dag w) a)) ((number w).symm (tip (dag w) a))

lemma color_src (A : Part n) (k : Fin (w (src A))) :
    color w (s (dag w) (frag w ⟨A,k⟩)) = {⟨src A,k⟩} := by
  simp only [color,s,Equiv.symm_apply_apply]
  exact congrArg (fun z : Fragment w => ({⟨src z.1,z.2⟩} : Finset (Atom w)))
    ((frag w).symm_apply_apply ⟨A,k⟩)

lemma color_link {u v} (ha : Link w u v) :
    color w (e (dag w) (arc w ha)) = pairTags w u v := by
  simp [color,e,arc,tail,tip]

lemma color_send (a : Wire w) (ha : live w a) :
    color w (e (dag w) (arc w (.send a ha))) = {tag w a} := by
  rw [color_link]
  rcases a with ⟨l,(_|p),k⟩
  · cases l <;> rfl
  · rfl

lemma color_recv (a : Wire w) (ha : live w a) :
    color w (e (dag w) (arc w (.recv a ha))) = {tag w a} := by
  rw [color_link]
  rfl

lemma local_contains {u v} (ha : Link w u v) :
    e (dag w) (arc w ha) ∈ localView w v :=
  (sees_edge _ _ _).mpr rfl

lemma store_rows (l : Label n) : row w l ⊆ (received w l).biUnion (color w) := by
  rintro ⟨j,k⟩ hj
  have he : j = l := (mem_row ..).mp hj
  subst j
  exact mem_biUnion.mpr ⟨_,local_contains w (.recv (trunk w l k) trivial),
    by rw [color_recv w (trunk w l k) trivial];exact mem_singleton_self _⟩

lemma port_rows (p : Port n) : rows w (need p) ⊆ (observed w p).biUnion (color w) := by
  rintro ⟨j,k⟩ hj
  have he : j ∈ need p := (mem_rows ..).mp hj
  exact mem_biUnion.mpr ⟨_,local_contains w (.recv (branch w j p k) he),
    by rw [color_recv w (branch w j p k) he];exact mem_singleton_self _⟩

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.color_src, ``Gadget.Col.color_link, ``Gadget.Col.color_send, ``Gadget.Col.color_recv, ``Gadget.Col.store_rows, ``Gadget.Col.port_rows] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
