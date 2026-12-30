import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryRow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain

/-! The shift register for a legal input is a finite context chain
with distinguished alternating states. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory InfoTheory.Bridge
noncomputable section

def roll {m : ℕ} (w : Words m) (b : Bool) := back m (Fin.snoc w b)

lemma roll_alt (b : Bool) (m : ℕ) : roll (altWord b m) (!b) = altWord (!b) m := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.snoc (altWord b m) (!b) : Words (m+2)) (Fin.last (m+1)) = _
    simp [altWord,altBit]
  change (Fin.snoc (altWord b m) (!b) : Words (m+2)) j.succ.castSucc = _
  rw [Fin.snoc_castSucc]
  change altBit b (m-(j.val+1)) = altBit (!b) (m-j.val)
  rw [show m-j.val = m-(j.val+1)+1 by omega,altBit,altBit_flip,Bool.not_not]

variable {μ : ProbabilityMeasure Paths}

def contextChain (hs : ShiftStationary μ) (hl : LegalPaths μ) (m : ℕ) :
    ReturnChain (Words (m+1)) where
  P w := (historyRow hs w).map (roll w)
  A := altWord false m
  B := altWord true m
  C := roll (altWord false m) false
  q := (historyRow hs (altWord false m)).pmf false
  hq := (historyRow hs _).nonneg _
  hu := by
    have h := (historyRow hs (altWord false m)).sum_one
    rw [Fintype.sum_bool] at h
    linarith [(historyRow hs (altWord false m)).nonneg true]
  sign w := spin (w (Fin.last m))
  bound w := by cases w (Fin.last m) <;> norm_num [spin]
  pos := by simp [altWord,altBit,spin]
  neg := by simp [altWord,altBit,spin]
  moveA f := by
    have h := (historyRow hs (altWord false m)).sum_one
    rw [Fintype.sum_bool] at h
    unfold av
    rw [← sum_pmf_mul_comp,Fintype.sum_bool,show roll (altWord false m) true = _ from roll_alt false m]
    rw [show (historyRow hs (altWord false m)).pmf true =
      1-(historyRow hs (altWord false m)).pmf false by linarith]
    rfl
  moveB f := by
    have h := (historyRow hs (altWord true m)).sum_one
    have h0 := historyRow_blocked hs hl (altWord true m) (by simp [altWord,altBit])
    rw [Fintype.sum_bool,h0,zero_add] at h
    unfold av
    rw [← sum_pmf_mul_comp,Fintype.sum_bool,h0,h,zero_mul,one_mul,zero_add,
      show roll (altWord true m) false = _ from roll_alt true m]
    rfl

lemma context_next (hs : ShiftStationary μ) (hl : LegalPaths μ) (m : ℕ)
    (g : Words (m+1) → ℝ) (w : Words (m+1)) :
    (contextChain hs hl m).next g w = av (historyRow hs w) (fun b => g (roll w b)) :=
  (sum_pmf_mul_comp (historyRow hs w) (roll w) g).symm

end
run_cmd do
  for result in #[``roll_alt, ``context_next] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
