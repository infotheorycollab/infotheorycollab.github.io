import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Spine
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}
variable {A : Type} {S : Finset (Vertex n g → A)} {x y : Vertex n g → A}

def project (x : Vertex n g → A) : Fin n → A := fun i => x (root g i)

theorem determined (hs : Stable (graph G g) S) (hx : x ∈ S) (hy : y ∈ S)
    (z : Vertex n g) (he : project x (label z) = project y (label z)) :
    x z = y z := by
  suffices ∀ k, ∀ w : Vertex n g, depth w = k →
      project x (label w) = project y (label w) → x w = y w from this _ z rfl he
  intro k
  induction k with
  | zero =>
    intro w hw h
    have hh : root g (label w) = w := unique (by simp) (by simp [hw])
    simpa only [project,hh] using h
  | succ k ih =>
    intro w hw h
    apply hs w x hx y hy
    intro v hv
    rcases hv with ⟨hl,hd⟩|⟨hd,_⟩
    · exact ih v (by omega) (by rw [← hl]; exact h)
    omega

theorem projection_stable (hs : Stable (graph G g) S) :
    Stable G (S.image project) := by
  intro i a ha b hb h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  apply hs (root g i) u hu v hv
  intro z hz
  rcases hz with ⟨_,hd⟩|⟨_,_,he⟩
  · rw [depth_root] at hd
    omega
  exact determined hs hu hv z (h _ (by simpa using he))

theorem no_gain (G : IndexCodingInstance n) (g : ℕ) (A : Type) [Fintype A] :
    independence (graph G g) A ≤ independence G A := by
  have hs := maximum_stable (graph G g) A
  have hi := (projection_stable hs).bound
  rw [card_image_of_injOn (fun u hu v hv he =>
    funext (fun z => determined hs hu hv z (congrFun he _)))] at hi
  exact hi

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.project, ``Sparse.determined, ``Sparse.projection_stable, ``Sparse.no_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
