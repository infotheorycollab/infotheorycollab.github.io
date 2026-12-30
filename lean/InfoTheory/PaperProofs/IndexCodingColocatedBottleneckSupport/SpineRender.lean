import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineRate
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineGirth
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PrimTags
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open CertGadget CertGadget.Enum Render
open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

abbrev EdgeList := List (ℕ × ℕ)
abbrev Task := ℕ × ℕ × EdgeList

def names (l : EdgeList) (G : IndexCodingInstance n) :=
  ∀ i j, G.sideInfo i j ↔ i ≠ j ∧ (i.val,j.val) ∈ l

def edgeTest (d : Task) (a : ℕ × ℕ) :=
  let w := width d.1 d.2.1
  let i := a.1 / w
  let j := a.2 / w
  let b := a.1 % w
  let c := a.2 % w
  (i = j ∧ b = c+1) ∨ (b = 0 ∧ c = tap d.1 i ∧ i ≠ j ∧ (i,j) ∈ d.2.2)

def size (d : Task) := d.2.1*width d.1 d.2.1
def edges (d : Task) :=
  (cross (List.range (size d)) (fun _ => List.range (size d))).filter
    (fun z => decide (edgeTest d z))

theorem render (g : ℕ) {l : EdgeList} (hl : names l G) :
    names (edges (g,n,l)) (graph G g) := by
  intro x y
  have hx : x.val ∈ List.range (size (g,n,l)) := List.mem_range.mpr x.isLt
  have hy : y.val ∈ List.range (size (g,n,l)) := List.mem_range.mpr y.isLt
  have hm : (x.val,y.val) ∈ cross (List.range (size (g,n,l)))
      (fun _ => List.range (size (g,n,l))) :=
    List.mem_flatMap.mpr ⟨x.val,hx,List.mem_map.mpr ⟨y.val,hy,rfl⟩⟩
  have ht : (graph G g).sideInfo x y ↔ edgeTest (g,n,l) (x.val,y.val) := by
    change Step x y ∨ Jump G x y ↔ _
    unfold Step Jump
    rw [hl (label x) (label y)]
    simp only [Ne,Fin.ext_iff]
    rfl
  simp only [edges,List.mem_filter,decide_eq_true_eq,hm,true_and,← ht]
  exact ⟨fun h => ⟨fun e => (graph G g).irrefl _ (e ▸ h),h⟩,And.right⟩

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.names, ``Sparse.edgeTest, ``Sparse.size, ``Sparse.edges, ``Sparse.render] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
