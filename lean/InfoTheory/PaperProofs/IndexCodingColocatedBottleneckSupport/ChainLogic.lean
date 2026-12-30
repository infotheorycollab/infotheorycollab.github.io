import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

abbrev Block (n : ℕ) := Finset (Fin n)

/-- A chain is specified by its local functional dependencies. At each
stage the new source is decoded from W and the next original input. The
other output forwards a function of W and R to the rest of the chain. -/
inductive Stages (h : Block n → ℝ) (S : Block n) :
    Block n → List (Block n) → Block n → ℝ → Prop
  | last {P} (dec : Recovers h P S) : Stages h S P [] ∅ 0
  | next {P U W R T : Block n} {us : List (Block n)} {b w : ℝ}
      (hw : h W ≤ w) (hr : h R ≤ w)
      (enc : Recovers h (P ∪ R) W) (dec : Recovers h (W ∪ U) R)
      (rest : Stages h S (W ∪ R) us T b) :
      Stages h S P (U::us) (R ∪ T) (w+b)

def Cover (h : Block n → ℝ) (S T U : Block n) (b : ℝ) :=
  ∃ L, h L ≤ b ∧ Recovers h (U ∪ L) (S ∪ T)

theorem lift_cover (hp : IsPolymatroid n h) {S T U P R W : Block n} {b w : ℝ}
    (hW : h W ≤ w) (hR : Recovers h (U ∪ W) R)
    (hP : Recovers h (U ∪ W) P) (hc : Cover h S T P b) :
    Cover h S (R ∪ T) U (w+b) := by
  obtain ⟨L,hL,hl⟩ := hc
  refine ⟨W ∪ L,(subadd hp _ _).trans (add_le_add hW hL),?_⟩
  rw [← union_assoc]
  have ht : Recovers h (U ∪ W ∪ L) (P ∪ L) :=
    join hp (enlarge hp hP subset_union_left) (by_inclusion subset_union_right)
  rw [← union_assoc S,union_comm S,union_assoc R]
  exact join hp (enlarge hp hR subset_union_left) (compose hp ht hl)

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.Stages, ``Chain.Cover, ``Chain.lift_cover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
