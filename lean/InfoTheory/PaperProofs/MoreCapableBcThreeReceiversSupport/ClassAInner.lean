import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassATheta

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]


variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

/-- Nair and Xia, ISIT 2012, Theorem 1. The outer index is U₃ and the
inner index together with the outer index represents the pair (U₂,U₃). -/
def nairXia : Set Rate := {r | Positive r ∧ ∃ l : Tower X,
  r.2.2 ≤ l.outer.info C ∧
  r.2.1 + r.2.2 ≤ l.middle B + l.outer.info C ∧
  r.2.1 + r.2.2 ≤ B.mutualInfo l.outer.mix - l.avg B ∧
  r.1 + r.2.1 + r.2.2 ≤ l.avg A + l.middle B + l.outer.info C ∧
  r.1 + r.2.1 + r.2.2 ≤ l.avg A + (B.mutualInfo l.outer.mix - l.avg B) ∧
  r.1 + r.2.1 + r.2.2 ≤ l.outer.avg A + l.outer.info C ∧
  r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix}

theorem inner (h : LN B C) (nx : nairXia A B C ⊆ capacity A B C) :
    supMC A B C ⊆ capacity A B C := by
  rintro r ⟨hr,l,h3,h2,h1,h12,hs⟩
  have hh := h l.outer
  have he : l.outer.info B + l.middle B = B.mutualInfo l.outer.mix - l.avg B := by
    rw [Layer.info,Tower.middle];ring
  apply nx
  refine ⟨hr,l,h3,add_le_add h2 h3,?_,add_le_add (add_le_add h1 h2) h3,?_,
    add_le_add h12 h3,hs⟩
  · rw [← he,add_comm (l.outer.info B)]
    exact add_le_add h2 (h3.trans hh)
  · rw [← he]
    linarith

open Lean in
run_cmd do
  for n in #[``inner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
