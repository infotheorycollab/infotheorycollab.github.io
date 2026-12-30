import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Record
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DialogueMean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Bridge Known.Operational
variable {n : ℕ} {M : Type} [Fintype M]
namespace Record

def source (a : ProbDist A) (n : ℕ) (m : ProbDist M) : ProbDist (Record M A n) :=
  (iidDist a n).prod m

theorem symbol_law (a : ProbDist A) (m : ProbDist M) (i : Fin n) :
    (source a n m).map (symbol i) = a := by
  have hf : (source a n m).fst = iidDist a n := by
    apply probDist_eq_of_pmf
    intro w
    simp [source,ProbDist.fst,ProbDist.prod,← mul_sum,m.sum_one]
  change (source a n m).map ((fun w : Fin n → A => w i) ∘ Prod.fst) = _
  rw [← map_comp_eq,map_fst_eq_fst,hf]
  apply probDist_eq_of_pmf
  intro x
  have hh := project_mean (iidDist a n) (fun w => w i) (fun b => if b = x then 1 else 0)
  have he := iidDist_sum_coord a (fun b => if b = x then 1 else 0) i
  simpa using hh.trans he

def privateEntropy (p : ProbDist (Record M A n)) := condEntropy (p.map Prod.swap)

theorem private_bounds [Nonempty M] (p : ProbDist (Record M A n)) :
    privateEntropy p ∈ Set.Icc (0:ℝ) (InfoTheory.log2 (Fintype.card M)) :=
  ⟨condEntropy_nonneg _,condEntropy_le_log2_card _⟩

end Record

namespace Dialogue
variable {L : Type} {u : List Bool}

theorem expect_const (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (r : ℝ) :
    expect (fun _ _ _ => r) c p q = r := by
  induction c generalizing p q with
  | endAt l => rfl
  | left f k ih => simp only [expect,ih,← sum_mul,ProbDist.sum_one,one_mul]
  | right g k ih => simp only [expect,ih,← sum_mul,ProbDist.sum_one,one_mul]

theorem expect_bounds (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    {F : ProbDist X → ProbDist Y → L → ℝ} {r s : ℝ}
    (h : ∀ x y l, F x y l ∈ Set.Icc r s) :
    expect F c p q ∈ Set.Icc r s :=
  ⟨(expect_const c p q r).symm.le.trans (expect_le c p q (fun x y l => (h x y l).1)),
    (expect_le c p q (G:=fun _ _ _ => s) (fun x y l => (h x y l).2)).trans_eq
      (expect_const c p q s)⟩
end Dialogue
open Lean in
run_cmd do
  for n in #[``Record.source, ``Record.symbol_law, ``Record.privateEntropy, ``Record.private_bounds, ``Dialogue.expect_const, ``Dialogue.expect_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
