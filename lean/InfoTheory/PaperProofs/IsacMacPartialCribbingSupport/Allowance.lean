import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.JointPrice
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PathBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

variable [NeZero n] [Nonempty M] [Nonempty N]

variable {O : Type} [Fintype O] [Nonempty O] (C : Channel A B X Y G H O D E)
open Decode

variable (decoder : ((Fin n → A) × (Fin n → B)) → (Fin n → O) → M × N)

def serialized := P.tree z (List.finRange n) (inputs M n C.a) (inputs N n C.b) []

def messages (v : Record M A n × Record N B n) := (v.1.2,v.2.2)

def allowance := (1 + average (inputs M n C.a) (inputs N n C.b)
    (fine (P.transition z C) Prod.fst Prod.fst messages decoder)) / n

def error := average (inputs M n C.a) (inputs N n C.b) (fun x y =>
  Decode.penalty (Bridge.piProdDist (P.transition z C (x,y))) (decoder (x.1,y.1)) (x.2,y.2))

theorem allowance_eq :
    P.allowance z C decoder = (1 + P.error z C decoder * log2 (Fintype.card (M × N))) / n := by
  simp only [allowance,error,average,fine,messages,sum_mul,mul_assoc]

theorem allowance_nonneg : 0 ≤ P.allowance z C decoder := by
  have hh : 0 ≤ log2 (Fintype.card (M × N)) := by
    rw [← Known.shannonEntropy_uniform]
    exact Bridge.shannonEntropy_nonneg _
  rw [allowance_eq]
  refine div_nonneg (add_nonneg zero_le_one (mul_nonneg ?_ hh)) (Nat.cast_nonneg _)
  unfold error average
  refine sum_nonneg fun x _ => mul_nonneg ((inputs M n C.a).nonneg x) (sum_nonneg fun y _ =>
    mul_nonneg ((inputs N n C.b).nonneg y) ?_)
  unfold Decode.penalty
  apply sum_nonneg
  intro w _
  exact mul_nonneg ((Bridge.piProdDist _).nonneg _) (by unfold miss; split <;> norm_num)

theorem source_hidden (u : ProbDist A) :
    Decode.hidden (inputs M n u) Prod.fst = log2 (Fintype.card M) := by
  have hf : (inputs M n u).fst = Bridge.iidDist u n := by
    apply Known.Operational.probDist_eq_of_pmf
    intro w
    simp [inputs,source,ProbDist.fst,ProbDist.prod,← mul_sum,ProbDist.sum_one]
  rw [Decode.hidden,Known.Operational.map_fst_eq_fst,hf,inputs,source,Bridge.shannonEntropy_prod,
    Known.shannonEntropy_uniform]
  ring
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.serialized, ``Policy.messages, ``Policy.allowance, ``Policy.error, ``Policy.allowance_eq, ``Policy.allowance_nonneg, ``Policy.source_hidden] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
