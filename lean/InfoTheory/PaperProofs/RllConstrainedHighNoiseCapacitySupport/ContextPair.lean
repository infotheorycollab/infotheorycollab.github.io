import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistorySuffix
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextRow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnPairs

/-! The actual two-context law at lag k is obtained by reading the
first and last contexts of a single stationary window. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory InfoTheory.Bridge
noncomputable section

variable {μ : ProbabilityMeasure Paths} {m : ℕ}

def contextPair (μ : ProbabilityMeasure Paths) (m k : ℕ) :=
  (windowLaw μ (m+k+1)).map (fun w =>
    (sectionWord 0 (m+1) w,sectionWord k (m+1) w))

lemma context_test (μ : ProbabilityMeasure Paths) (m k : ℕ)
    (g : Words (m+1) × Words (m+1) → ℝ) :
    av (contextPair μ m k) g = av (windowLaw μ (m+k+1)) (fun w =>
      g (sectionWord 0 (m+1) w,sectionWord k (m+1) w)) :=
  (sum_pmf_mul_comp (windowLaw μ (m+k+1)) (fun w =>
    (sectionWord 0 (m+1) w,sectionWord k (m+1) w)) g).symm

lemma context_front (m k : ℕ) (w : Words (m+k+1)) (b : Bool) :
    sectionWord 0 (m+1) (Fin.snoc w b : Words (m+k+2)) =
      sectionWord 0 (m+1) w := by
  funext i
  have h : i.val < m+k+1 := by omega
  change bitAt (0+i.val) _ = bitAt (0+i.val) _
  simp only [zero_add,bitAt,dite_eq_left h,dite_eq_left (show i.val < m+k+2 by omega)]
  change (Fin.snoc w b : Words (m+k+2)) (⟨i.val,h⟩ : Fin (m+k+1)).castSucc = _
  rw [Fin.snoc_castSucc]

lemma context_back (m k : ℕ) (w : Words (m+k+1)) (b : Bool) :
    sectionWord (k+1) (m+1) (Fin.snoc w b : Words (m+k+2)) =
      roll (sectionWord k (m+1) w) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change bitAt (k+1+m) _ = (Fin.snoc (sectionWord k (m+1) w) b : Words (m+2)) (Fin.last (m+1))
    rw [Fin.snoc_last, show k+1+m = m+k+1 by omega]
    simp only [bitAt,dite_eq_left (show m+k+1 < m+k+2 by omega)]
    exact Fin.snoc_last _ _
  change bitAt (k+1+j.val) _ =
    (Fin.snoc (sectionWord k (m+1) w) b : Words (m+2)) j.succ.castSucc
  rw [Fin.snoc_castSucc]
  change _ = bitAt (k+(j.val+1)) w
  rw [show k+1+j.val = k+(j.val+1) by omega]
  have h : k+(j.val+1) < m+k+1 := by omega
  simp only [bitAt,dite_eq_left h,dite_eq_left (show k+(j.val+1) < m+k+2 by omega)]
  change (Fin.snoc w b : Words (m+k+2)) (⟨k+(j.val+1),h⟩ : Fin (m+k+1)).castSucc = _
  rw [Fin.snoc_castSucc]

def contextProcess (hs : ShiftStationary μ) (hl : LegalPaths μ)
    (hm : MarkovOrder μ (m+1)) : PairProcess (contextChain hs hl m) where
  π := windowLaw μ (m+1)
  pair := contextPair μ m
  initial f := by
    rw [context_test]
    have he (x : Words (m+1)) : sectionWord 0 (m+1) x = x := by
      funext j
      simp [sectionWord,bitAt,j.isLt]
    simp only [Nat.add_zero,he]
  left k g := by
    rw [context_test]
    unfold av
    rw [sum_pmf_mul_comp (windowLaw μ (m+k+1)) (sectionWord 0 (m+1)) g]
    rw [show (windowLaw μ (m+k+1)).map (sectionWord 0 (m+1)) = windowLaw μ (m+1)
      from (fromPaths μ hs).window _ _ _ (by omega)]
  right k g := by
    rw [context_test]
    unfold av
    rw [sum_pmf_mul_comp (windowLaw μ (m+k+1)) (sectionWord k (m+1)) g]
    rw [show (windowLaw μ (m+k+1)).map (sectionWord k (m+1)) = windowLaw μ (m+1)
      from (fromPaths μ hs).window _ _ _ (by omega)]
  step k h g := by
    rw [context_test,context_test]
    change av (windowLaw μ (m+k+2)) _ = _
    rw [suffix_step hs hm k]
    apply congrArg (av (windowLaw μ (m+k+1)))
    funext w
    simp only [context_front,context_back,context_next,av_scale]

end
run_cmd do
  for result in #[``context_test, ``context_front, ``context_back] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
