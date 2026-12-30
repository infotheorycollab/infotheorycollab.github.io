import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryCylinder

/-! The actual conditional law after any stationary word, with a
legal zero continuation assigned to unused contexts. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset MeasureTheory InfoTheory.Bridge
noncomputable section

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) {n : ℕ}

include hs in
lemma history_snoc_mass (w : Words n) :
    ∑ b, (windowLaw μ (n+1)).pmf (Fin.snoc w b) = (windowLaw μ n).pmf w := by
  have h := (fromPaths μ hs).window (n+1) 0 n (by omega)
  have he : (fun x : Words (n+1) => fun i : Fin n => bitAt (0+i.val) x) = front n := by
    funext x i
    simp [bitAt,front,show i.val < n+1 by omega]
    rfl
  rw [he] at h
  have ht := sum_pmf_mul_comp (windowLaw μ (n+1)) (front n)
    (fun z => if z = w then (1:ℝ) else 0)
  change (windowLaw μ (n+1)).map (front n) = windowLaw μ n at h
  rw [h,← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp,Fintype.sum_prod_type] at ht
  have e (x : Words n) (b : Bool) : front n (Fin.snoc x b) = x := by funext i; simp [front]
  simpa [e] using ht

def historyRow (hs : ShiftStationary μ) (w : Words n) : ProbDist Bool where
  pmf b := if (windowLaw μ n).pmf w = 0 then (if b then 0 else 1)
    else (windowLaw μ (n+1)).pmf (Fin.snoc w b)/(windowLaw μ n).pmf w
  nonneg b := by
    split
    · split <;> norm_num
    exact div_nonneg ((windowLaw μ (n+1)).nonneg _) ((windowLaw μ n).nonneg _)
  sum_one := by
    by_cases hz : (windowLaw μ n).pmf w = 0
    · simp [hz]
    simp only [if_neg hz,← sum_div,history_snoc_mass hs,div_self hz]

lemma historyRow_mass (w : Words n) (b : Bool) :
    (windowLaw μ n).pmf w * (historyRow hs w).pmf b =
      (windowLaw μ (n+1)).pmf (Fin.snoc w b) := by
  by_cases h : (windowLaw μ n).pmf w = 0
  · have hu := single_le_sum
      (f := fun c : Bool => (windowLaw μ (n+1)).pmf (Fin.snoc w c))
      (fun _ _ => (windowLaw μ (n+1)).nonneg _) (mem_univ b)
    rw [history_snoc_mass hs,h] at hu
    rw [h,zero_mul]
    exact le_antisymm ((windowLaw μ (n+1)).nonneg _) hu
  simp only [historyRow,if_neg h,mul_div_cancel₀ _ h]

lemma historyRow_blocked (hl : LegalPaths μ) (w : Words (n+1)) (hw : w (Fin.last n) = true) :
    (historyRow hs w).pmf true = 0 := by
  have he : (windowLaw μ (n+2)).pmf (Fin.snoc w true) = 0 := by
    rcases ((windowLaw μ (n+2)).nonneg (Fin.snoc w true)).eq_or_lt with h|h
    · exact h.symm
    have hi := fromPaths_legal μ hs hl _ _ h n (by omega)
    have h1 : bitAt n (Fin.snoc w true : Words (n+2)) = true := by
      simp only [bitAt, dif_pos (show n < n+2 by omega), dif_pos (show n+1 < n+2 by omega)]
      change (Fin.snoc w true : Words (n+2)) (Fin.last n).castSucc = _
      rw [Fin.snoc_castSucc,hw]
    have h2 : bitAt (n+1) (Fin.snoc w true : Words (n+2)) = true := by
      simp only [bitAt, dif_pos (show n < n+2 by omega), dif_pos (show n+1 < n+2 by omega)]
      change (Fin.snoc w true : Words (n+2)) (Fin.last (n+1)) = _
      rw [Fin.snoc_last]
    exact False.elim (by simpa [h2] using hi h1)
  simp [historyRow,he]

end
run_cmd do
  for result in #[``history_snoc_mass, ``historyRow_mass, ``historyRow_blocked] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
