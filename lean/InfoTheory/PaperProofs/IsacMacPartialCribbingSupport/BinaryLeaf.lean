import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Trace
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

def andLoss (a b : Bool) (u : Bool × Bool) : ℝ :=
  if (a && b) = (u.1 && u.2) then 0 else 1

def prob (a : ProbDist Bool) := a.pmf true

theorem prob_range (a : ProbDist Bool) : prob a ∈ Icc (0:ℝ) 1 :=
  ⟨a.nonneg _,Bridge.pmf_le_one a _⟩

theorem complement (a : ProbDist Bool) : a.pmf false = 1-prob a := by
  have h := a.sum_one
  rw [Fintype.sum_bool] at h
  unfold prob
  linarith

theorem entropy_bit (a : ProbDist Bool) : shannonEntropy a = binary (prob a) := by
  unfold binary
  rw [← Known.binaryEntropy_eq_binEntropy (prob_range a).1 (prob_range a).2,
    shannonEntropy,Fintype.sum_bool,complement]
  rfl

theorem risk_bit (a b : ProbDist Bool) (g : Bool → Bool × Bool) :
    loss (prob a) (prob b) ≤ risk a b andLoss g := by
  unfold loss risk
  have h : 0 ≤ ∑ y, a.pmf false*b.pmf y*andLoss false y (g false) :=
    sum_nonneg fun y _ => mul_nonneg (mul_nonneg (a.nonneg _) (b.nonneg _))
      (by unfold andLoss; split <;> norm_num)
  rw [Fintype.sum_bool]
  apply le_add_of_le_of_nonneg _ h
  rw [Fintype.sum_bool,complement b]
  by_cases he : ((g true).1 && (g true).2) = true
  · simpa [andLoss,he,prob] using mul_le_mul_of_nonneg_left
      (min_le_right (prob b) (1-prob b)) (a.nonneg true)
  have hn := Bool.eq_false_iff.mpr he
  simpa [andLoss,hn,prob] using mul_le_mul_of_nonneg_left
    (min_le_left (prob b) (1-prob b)) (a.nonneg true)

theorem leaf_trace (a b : ProbDist Bool) (g h : Bool → Bool × Bool) :
    ∃ R : Trace 0 (shannonEntropy a,shannonEntropy b,risk a b andLoss g,risk b a andLoss h),
      R.fromPair (prob a) (prob b) := by
  refine ⟨{ L := Unit
            w := ProbDist.uniform
            p := fun _ _ => prob a
            q := fun _ _ => prob b
            rp := fun _ _ => prob_range a
            rq := fun _ _ => prob_range b
            one := fun _ hi => False.elim (by omega)
            bp := fun _ hi => False.elim (by omega)
            bq := fun _ hi => False.elim (by omega)
            rate := ?_
            loss := ?_ },fun _ => ⟨rfl,rfl⟩⟩
  · simp [total,ProbDist.uniform,entropySum,entropy_bit]
  simpa [distortion,ProbDist.uniform,err] using add_le_add (risk_bit a b g) (risk_bit b a h)

open Lean in
run_cmd do
  for n in #[``prob_range, ``complement, ``entropy_bit, ``risk_bit, ``leaf_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
