import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Spine
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

variable {x y z : Vertex n g}

def Near (G : IndexCodingInstance n) (x y : Vertex n g) :=
  (graph G g).sideInfo x y ∨ (graph G g).sideInfo y x

theorem bipartite (h : (graph G g).sideInfo x y) : depth x % 2 ≠ depth y % 2 := by
  rcases h with ⟨_,he⟩|⟨hx,hy,_⟩
  · omega
  rw [hx,hy,tap]
  have e (i : ℕ) : (2*g+2)*(i+1) = 2*((g+1)*(i+1)) := by ring
  rw [e]
  omega

theorem oriented (h : (graph G g).sideInfo x y) : ¬(graph G g).sideInfo y x := by
  have hp := tap_large g (label x).val
  have hq := tap_large g (label y).val
  rintro (⟨_,hs⟩|⟨ha,hb,_⟩) <;> rcases h with ⟨_,hu⟩|⟨hc,hd,_⟩ <;> omega

theorem step_in (h : Step y x) (k : Step z x) : y = z :=
  unique (h.1.trans k.1.symm) (h.2.trans k.2.symm)

theorem step_out (h : Step x y) (k : Step x z) : y = z :=
  unique (h.1.symm.trans k.1) (Nat.succ.inj (h.2.symm.trans k.2))

theorem jump_in (h : Jump G y x) (k : Jump G z x) : y = z :=
  unique (Fin.ext (tap_inj (h.2.1.symm.trans k.2.1))) (h.1.trans k.1.symm)

theorem indegree (G : IndexCodingInstance n) (x : Vertex n g) :
    (univ.filter (fun y => (graph G g).sideInfo y x)).card ≤ 2 := by
  let a := univ.filter (fun y => Step y x)
  let b := univ.filter (fun y => Jump G y x)
  have ha : a.card ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
    step_in (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hb : b.card ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
    jump_in (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hs : univ.filter (fun y => (graph G g).sideInfo y x) ⊆ a ∪ b := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card hs).trans ((card_union_le a b).trans (by omega))

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.Near, ``Sparse.bipartite, ``Sparse.oriented, ``Sparse.step_in, ``Sparse.step_out, ``Sparse.jump_in, ``Sparse.indegree] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
