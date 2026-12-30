import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

/-- A chain for each requested message. Cross-arcs tap distinct odd positions,
separated from each other and from the root by more than the required girth. -/
def tap (g i : ℕ) := (2*g+2)*(i+1)+1
def width (g n : ℕ) := tap g n+1
abbrev Vertex (n g : ℕ) := Fin (n*width g n)
def label (x : Vertex n g) : Fin n := (finProdFinEquiv.symm x).1
def depth (x : Vertex n g) : ℕ := (finProdFinEquiv.symm x).2.val
def root (g : ℕ) (i : Fin n) : Vertex n g :=
  finProdFinEquiv (i,⟨0,Nat.succ_pos _⟩)

theorem spaced {i j : ℕ} (h : i < j) : tap g i + g < tap g j := by
  unfold tap
  nlinarith [Nat.mul_le_mul_left (2*g+2) (show i+1 ≤ j by omega)]

theorem tap_large (g i : ℕ) : g+1 < tap g i := by
  unfold tap
  nlinarith

theorem tap_inj {i j : ℕ} (h : tap g i = tap g j) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · have := spaced (g:=g) h'; omega
  · exact h'
  have := spaced (g:=g) h'; omega

def port (g : ℕ) (i j : Fin n) : Vertex n g :=
  finProdFinEquiv (j,⟨tap g i.val,by
    have := spaced (g:=g) i.isLt
    unfold width
    omega⟩)

@[simp] theorem label_root (g : ℕ) (i : Fin n) : label (root g i) = i := by simp [label,root]
@[simp] theorem depth_root (g : ℕ) (i : Fin n) : depth (root g i) = 0 := by simp [depth,root]
@[simp] theorem label_port (g : ℕ) (i j : Fin n) : label (port g i j) = j := by simp [label,port]
@[simp] theorem depth_port (g : ℕ) (i j : Fin n) : depth (port g i j) = tap g i.val := by
  simp [depth,port]

theorem unique {x y : Vertex n g} (hl : label x = label y) (hd : depth x = depth y) :
    x = y := finProdFinEquiv.symm.injective (Prod.ext hl (Fin.ext hd))

def Step (x y : Vertex n g) := label x = label y ∧ depth x = depth y + 1
def Jump (G : IndexCodingInstance n) (x y : Vertex n g) :=
  depth x = 0 ∧ depth y = tap g (label x).val ∧ G.sideInfo (label x) (label y)

def graph (G : IndexCodingInstance n) (g : ℕ) : IndexCodingInstance (n*width g n) where
  sideInfo x y := Step x y ∨ Jump G x y
  irrefl x := by
    rintro (⟨_,h⟩|⟨_,_,h⟩)
    · omega
    exact G.irrefl _ h

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.tap, ``Sparse.spaced, ``Sparse.tap_large, ``Sparse.tap_inj, ``Sparse.port, ``Sparse.unique, ``Sparse.graph] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
