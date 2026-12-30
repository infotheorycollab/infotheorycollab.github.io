import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.PlanCode

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- A family of channel codes with a common success event for all inputs. -/
structure Book (G : Type) [AddCommGroup G] where
  X : Type
  K : Type
  L : Type
  [fx : Fintype X]
  [fk : Fintype K]
  [fl : Fintype L]
  [nx : Nonempty X]
  [nk : Nonempty K]
  [nl : Nonempty L]
  D : Scheme G
  enc : X → G
  fst : G → K
  snd : G → G → L
  dec : K → L → X
  correct : ∀ m t z, D.code.read (D.code.first (t+z)) (D.code.aux t) = D.code.shift t+z →
    dec (fst (t+z)) (snd t (enc m+z)) = m

attribute [instance] Book.fx Book.fk Book.fl Book.nx Book.nk Book.nl

def Book.forward (C : Book G) [Subsingleton C.K] : Book G where
  X := C.X
  K := Unit
  L := C.X
  D := C.D
  enc := C.enc
  fst := fun _ => ()
  snd := fun t b => C.dec (C.fst 0) (C.snd t b)
  dec := fun _ => id
  correct := by
    intro m t z h
    change C.dec (C.fst 0) (C.snd t (C.enc m + z)) = m
    rw [Subsingleton.elim (C.fst 0) (C.fst (t+z))]
    exact C.correct m t z h

def Book.full (D : Scheme G) : Book G where
  X := G
  K := D.K
  L := D.L × G
  D := D
  enc := id
  fst := D.code.first
  snd := fun t b => (D.code.aux t,b+D.code.shift t)
  dec := fun k l => l.2-D.code.read k l.1
  correct := by
    intro m t z h
    simp only [h,id_eq]
    abel

def Book.restrict (C : Book G) {X : Type} [Fintype X] [Nonempty X] (i : X ↪ C.X) :
    Book G where
  X := X
  K := C.K
  L := C.L
  D := C.D
  enc := C.enc ∘ i
  fst := C.fst
  snd := C.snd
  dec := fun k l => Function.invFun i (C.dec k l)
  correct := by
    intro m t z h
    rw [Function.comp_apply,C.correct _ t z h]
    exact Function.leftInverse_invFun i.injective _

theorem Book.transfer {M K L n : ℕ} [NeZero M] (ν : ProbDist G)
    (C : Book (Word G n)) (hm : M ≤ Fintype.card C.X)
    (hk : Fintype.card C.K ≤ K) (hl : Fintype.card C.L ≤ L) :
    ∃ (enc : Fin M → Word G n) (o : Word G n → Fin K)
      (p : Word (G × G) n → Fin L) (d : Fin K × Fin L → Fin M),
      twoObserverAvgError (km ν) n M K L enc o p d ≤ 1-C.D.code.success (iidDist ν n) := by
  let b : Fin M ↪ C.X := (Fin.castLEEmb hm).trans (Fintype.equivFin C.X).symm.toEmbedding
  let i : C.K ↪ Fin K := (Fintype.equivFin C.K).toEmbedding.trans (Fin.castLEEmb hk)
  let j : C.L ↪ Fin L := (Fintype.equivFin C.L).toEmbedding.trans (Fin.castLEEmb hl)
  let enc := C.enc ∘ b
  let o := i ∘ C.fst
  let p := fun z : Word (G × G) n => j (C.snd (Prod.fst ∘ z) (Prod.snd ∘ z))
  let d := fun r : Fin K × Fin L =>
    Function.invFun b (C.dec (Function.invFun i r.1) (Function.invFun j r.2))
  refine ⟨enc,o,p,d,average ν _ _ _ _ fun m => failure_bound ν _ _ _ _ C.D m ?_⟩
  intro t z hw
  change Function.invFun b (C.dec (Function.invFun i (i (C.fst (t+z))))
    (Function.invFun j (j (C.snd t (C.enc (b m)+z))))) = m
  rw [Function.leftInverse_invFun i.injective _,Function.leftInverse_invFun j.injective _,
    C.correct _ _ _ hw]
  exact Function.leftInverse_invFun b.injective _
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.Book.transfer, ``Nested.Book.full, ``Nested.Book.forward, ``Nested.Book.restrict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
