import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeRow

/-! A whole multi-threshold recovery stage, for any outer algorithm
meeting the prescribed list sizes and agreement cutoffs. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Nested Mesh
open scoped Classical

variable {a b w m N L H : ℕ} {p : ℝ} {C U A : Type} [DecidableEq A]
    {G : Inner a m} (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)
    (D : Piece p) {ℓ g : Fin D.scheme.n → ℕ} (R : Recovery X ℓ g H)

def stage (ha : b+w ≤ a) (hm : 0 < m) (hn : 0 < N)
    (hX : Function.Injective X) (hg : ∀ j, g j ≤ D.g N j)
    (hl : ∀ j (y : Received m N) i, (lists G b E (D.t j) y i).card ≤ ℓ j) :
    Tree G p (b+w) N (D.scheme.n*H*L) (C × U) := by
  apply join T E X ha hX (union E X R D.t G b)
  · simpa using union_bound E X R D.t hl
  intro z y hy
  let S j := lists G b E (D.t j) y
  obtain ⟨j,hj⟩ := cover (X z.1) (dist G (combine T E X z) y)
    (fun i => by unfold dist;positivity) hn D.scheme.width S D.scheme.a
    (fun j i h => lists_mem T E X ha hm z y i h) D.scheme.area (sum_dist hm hy)
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,R.complete j (S j)
    (hl j y) _ ((hg j).trans hj)⟩

open Lean in
run_cmd do
  for n in #[``stage] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
