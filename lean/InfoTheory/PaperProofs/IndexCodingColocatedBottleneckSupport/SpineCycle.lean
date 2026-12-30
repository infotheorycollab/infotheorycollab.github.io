import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineEdges
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

variable {S : Finset (Vertex n g)} {x : Vertex n g}

/-- A cycle's vertex set has two distinct neighbors per vertex. This
condition also permits chords or several components. -/
def Two (G : IndexCodingInstance n) (S : Finset (Vertex n g)) :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ Near G x y ∧ Near G x z

theorem peak (hs : Two G S) (hx : x ∈ S) (hm : ∀ y ∈ S, depth y ≤ depth x) :
    ∃ i, depth x = tap g i := by
  obtain ⟨y,hy,z,hz,hne',h,k⟩ := hs x hx
  have hu : 0 < depth x := by
    have hn : depth x % 2 ≠ depth y % 2 := h.elim bipartite (fun t => (bipartite t).symm)
    have := hm y hy
    omega
  by_contra! hne
  have he (w) (hw : w ∈ S) (h : Near G x w) : Step x w := by
    rcases h with (ht|hj)|(ht|hj)
    · exact ht
    · exact (hu.ne' hj.1).elim
    · have hu' := hm w hw
      have := ht.2
      omega
    exact (hne _ hj.2.1).elim
  exact hne' (step_out (he y hy h) (he z hz k))

theorem descend (hs : Two G S) (hx : x ∈ S) (hp : 0 < depth x)
    (hn : ∀ y ∈ S, ¬ Jump G y x) : ∃ y ∈ S, depth x = depth y + 1 := by
  obtain ⟨y,hy,z,hz,hne,h,k⟩ := hs x hx
  have he (w) (hw : w ∈ S) (h : Near G x w) : Step x w ∨ Step w x := by
    rcases h with (ht|hj)|(ht|hj)
    · exact .inl ht
    · exact (hp.ne' hj.1).elim
    · exact .inr ht
    exact (hn w hw hj).elim
  rcases he y hy h with ha|ha
  · exact ⟨y,hy,ha.2⟩
  rcases he z hz k with hb|hb
  · exact ⟨z,hz,hb.2⟩
  exact (hne (step_in ha hb)).elim

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.Two, ``Sparse.peak, ``Sparse.descend] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
