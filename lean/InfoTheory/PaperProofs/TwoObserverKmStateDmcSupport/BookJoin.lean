import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Book
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.AppendPlan

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G] {n m : ℕ}

def Book.joined (C : Book (Word G n)) (D : Book (Word G m)) :
    Book (Word G (n+m)) where
  X := C.X × D.X
  K := C.K × D.K
  L := C.L × D.L
  D := join C.D D.D
  enc := fun x => Fin.append (C.enc x.1) (D.enc x.2)
  fst := fun s => (C.fst (fun i => s (Fin.castAdd m i)),D.fst (fun i => s (Fin.natAdd n i)))
  snd := fun t b => (C.snd (fun i => t (Fin.castAdd m i)) (fun i => b (Fin.castAdd m i)),
    D.snd (fun i => t (Fin.natAdd n i)) (fun i => b (Fin.natAdd n i)))
  dec := fun k l => (C.dec k.1 l.1,D.dec k.2 l.2)
  correct := by
    rintro ⟨x,y⟩ t z
    obtain ⟨⟨u,v⟩,hu⟩ := (Fin.appendEquiv (α:=G) n m).surjective t
    obtain ⟨⟨a,b⟩,ha⟩ := (Fin.appendEquiv (α:=G) n m).surjective z
    change Fin.append u v = t at hu
    change Fin.append a b = z at ha
    subst t z
    have h (w x : Word G n) (y z : Word G m) :
        Fin.append w y = Fin.append x z ↔ w = x ∧ y = z :=
      (Fin.appendEquiv (α:=G) n m).injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq w y x z))
    simp only [join,append_add,h,Fin.append_left,Fin.append_right,Prod.mk.injEq]
    rintro ⟨hx,hy⟩
    exact ⟨C.correct x u a hx,D.correct y v b hy⟩

/-- Achievability in the closure, with a single (maximal) error event. -/
def Region (ν : ProbDist G) (a b r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : Book (Word G n), C.D.code.success (iidDist ν n) ≥ 1 - ε ∧
      (Fintype.card C.K:ℝ) ≤ 2^((n:ℝ)*(a+ε)) ∧
      (Fintype.card C.L:ℝ) ≤ 2^((n:ℝ)*(b+ε)) ∧
      2^((n:ℝ)*(r-ε)) ≤ (Fintype.card C.X:ℝ)
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.Book.joined, ``Nested.Region] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
