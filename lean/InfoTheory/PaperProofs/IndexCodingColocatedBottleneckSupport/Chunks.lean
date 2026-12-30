import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Mathlib.Algebra.Group.Fin.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chunks
variable {n p q M : ℕ} {A B : Type}

abbrev Others (i : Fin n) := {j : Fin n // j ≠ i}

theorem others_card (i : Fin n) : Fintype.card (Others i) = n-1 := by
  simpa [Others] using Fintype.card_subtype_compl (fun j => j = i)

theorem cancel_sum [AddCommGroup A] {i : Fin n} {f g : Fin n → A}
    (h : ∑ j, f j = ∑ j, g j) (ho : ∀ j, j ≠ i → f j = g j) : f i = g i := by
  have he : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j :=
    sum_congr rfl fun j hj => ho j (mem_erase.mp hj).1
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ g (mem_univ i),he] at h
  exact add_right_cancel h

abbrev Split (n M : ℕ) (A B : Type) := ∀ i : Fin n, Fin M ↪ A × (Others i → B)

section
variable [AddCommGroup A] [AddCommGroup B] (e : Split n M A B)

def rest (x : Fin n → Fin M) := ∑ i, (e i (x i)).1

def part (j i : Fin n) (a : Fin M) : B :=
  if h : j ≠ i then (e i a).2 ⟨j,h⟩ else 0

def packet (j : Fin n) (x : Fin n → Fin M) :=
  (x j,∑ i, part e j i (x i))

theorem recover (i : Fin n) (x y : Fin n → Fin M)
    (hr : rest e x = rest e y) (hp : ∀ j, i ≠ j → packet e j x = packet e j y) :
    x i = y i := by
  have same (k : Fin n) (h : k ≠ i) : x k = y k := congrArg Prod.fst (hp k h.symm)
  apply (e i).injective
  apply Prod.ext
  · exact cancel_sum (i := i) (f := fun j => (e j (x j)).1)
      (g := fun j => (e j (y j)).1) hr fun j hj => by rw [same j hj]
  funext j
  have hs : ∑ k, part e j.val k (x k) = ∑ k, part e j.val k (y k) :=
    congrArg Prod.snd (hp j.val j.property.symm)
  have hc := cancel_sum (i := i) hs (fun k hk => by rw [same k hk])
  simpa [part,j.property] using hc
end

def bits (n p q : ℕ) := n*p+(q-p)*(n-1)

theorem split_exists (n p q : ℕ) :
    Nonempty (Split n (2^bits n p q) (Fin (2^(n*p))) (Fin (2^(q-p)))) := by
  have h (i : Fin n) : Fintype.card (Fin (2^bits n p q)) =
      Fintype.card (Fin (2^(n*p)) × (Others i → Fin (2^(q-p)))) := by
    simp [others_card,bits,pow_add,pow_mul]
  exact ⟨fun i => (Fintype.equivOfCardEq (h i)).toEmbedding⟩

end Chunks

open Lean in
run_cmd do
  for n in #[``Chunks.others_card, ``Chunks.cancel_sum, ``Chunks.rest, ``Chunks.part, ``Chunks.packet, ``Chunks.recover, ``Chunks.bits, ``Chunks.split_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
