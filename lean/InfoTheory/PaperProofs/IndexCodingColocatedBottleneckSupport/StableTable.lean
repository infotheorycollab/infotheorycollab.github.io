import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Rendering
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactSearch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

abbrev Witness := ℕ × ℕ × List (List ℕ)
abbrev Data := Digraph × Witness

def time (d : Data) := d.2.1+1
def size (d : Data) := d.2.2.1+1
def read (d : Data) (i k : ℕ) := (d.2.2.2.getD i []).getD k 0 % 2^(time d)
def same (d : Data) (i j k : ℕ) := read d i k = read d j k
def linked (g : Digraph) (k l : ℕ) := k ≠ l ∧ (k,l) ∈ g.2

def valid (d : Data) := ∀ i < size d, ∀ j < size d,
  ((∀ l < count d.1, same d i j l) → i = j) ∧
  ∀ k < count d.1, (∀ l < count d.1, linked d.1 k l → same d i j l) → same d i j k

def alphabet (t : ℕ) : Fin (2^t) ≃ Word t := Fintype.equivOfCardEq (by simp [Word])
def row (d : Data) (i : Fin (size d)) : TupleOf (count d.1) (time d) :=
  fun k => alphabet _ ⟨read d i k,Nat.mod_lt _ (by positivity)⟩

theorem same_iff (d : Data) (i j : Fin (size d)) (k : Fin (count d.1)) :
    same d i j k ↔ row d i k = row d j k := by
  rw [row,row,(alphabet _).injective.eq_iff,Fin.ext_iff]
  rfl

theorem link_iff (g : Digraph) (i j : Fin (count g)) :
    linked g i j ↔ (inst g).sideInfo i j := by simp [linked,inst,Fin.ext_iff]

theorem sound (d : Data) (h : valid d) : size d ≤ alpha (inst d.1) (time d) := by
  have hi : Function.Injective (row d) := by
    intro i j he
    apply Fin.ext
    exact (h _ i.isLt _ j.isLt).1 fun l hl =>
      (same_iff d i j ⟨l,hl⟩).mpr (congrFun he _)
  have hs : Stable (inst d.1) (univ.image (row d)) := by
    intro k x hx y hy he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (same_iff d i j k).mp ((h _ i.isLt _ j.isLt).2 k k.isLt fun l hl hh =>
      (same_iff d i j ⟨l,hl⟩).mpr (he _ ((link_iff _ k ⟨l,hl⟩).mp hh)))
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fin] using hs.bound

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.same_iff, ``UpperCut.link_iff, ``UpperCut.sound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
