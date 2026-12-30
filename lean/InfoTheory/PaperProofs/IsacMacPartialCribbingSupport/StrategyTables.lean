import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RandomTable
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Record
open scoped Classical
namespace Packing
variable {I J A B K L X Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [Fintype K] [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}

theorem source_table (a : ProbDist X) (p : ProbDist K) (r : ProbDist A)
    (f : Record (K × A) X n → ℝ) :
    mean (source a n (p.prod r)) f =
    mean (source a n p) (fun x => mean r (fun t => f (x.1,x.2,t))) := by
  simp only [source,prod_mean]

/-- Any payoff of both records and both description pairs has the
same expectation under private random tables as under the product
of the two conditional description laws. The selected rows may
depend on both records through the physical transcript. -/
theorem strategy_tables (a : ProbDist X) (b : ProbDist Y) (p : ProbDist K) (q : ProbDist L)
    (P : I → ProbDist A) (Q : J → ProbDist B)
    (i : Record K X n → Record L Y n → I) (j : Record K X n → Record L Y n → J)
    (f : Record K X n → Record L Y n → A × B → ℝ) :
    mean (source a n (p.prod (table P))) (fun u =>
      mean (source b n (q.prod (table Q))) (fun v =>
        let x := (u.1,u.2.1)
        let y := (v.1,v.2.1)
        f x y (u.2.2 (i x y),v.2.2 (j x y)))) =
    mean (source a n p) (fun x => mean (source b n q) (fun y =>
      mean ((P (i x y)).prod (Q (j x y))) (f x y))) := by
  rw [source_table]
  apply mean_congr
  intro x _
  simp_rw [source_table b q]
  rw [mean_swap]
  apply mean_congr
  intro y _
  have h := pair_tables P Q (i x y) (j x y) (f x y)
  rw [prod_mean] at h
  exact h
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.source_table, ``Packing.strategy_tables] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
