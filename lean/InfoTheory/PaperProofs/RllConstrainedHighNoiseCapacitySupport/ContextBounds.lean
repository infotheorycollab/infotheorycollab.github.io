import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ContextPair
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectLimit

/-! Bounds on the probability of the alternating zero state and its
departure rate, with the conditioning event proved non-null. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset InfoTheory.Bridge
noncomputable section

lemma atom_le_test {X : Type} [Fintype X] (P : ProbDist X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : X) (hx : f x = 1) : P.pmf x ≤ av P f := by
  simpa only [hx,mul_one,av] using (single_le_sum (f := fun y => P.pmf y*f y)
    (fun y _ => mul_nonneg (P.nonneg _) (hf y)) (mem_univ x))

variable {μ : ProbabilityMeasure Paths} {m : ℕ} (hs : ShiftStationary μ)
    (hl : LegalPaths μ) (hm : MarkovOrder μ (m+1))

lemma context_one_mass (hs : ShiftStationary μ) (m : ℕ) :
    (windowLaw μ (m+1)).pmf (altWord true m) ≤ (1-(fromPaths μ hs).bias)/2 := by
  let P := windowLaw μ (m+1)
  have h := atom_le_test P (fun x => if bitAt m x then 1 else 0)
    (fun _ => by split <;> norm_num) (altWord true m) (by simp [bitAt,altWord,altBit])
  unfold av at h
  rw [sum_pmf_mul_comp P (bitAt m) (fun b => if b then 1 else 0)] at h
  simp at h
  rw [← (fromPaths μ hs).moments.single (m+1) m (by omega)]
  change P.pmf _ ≤ (1-meanSign (P.map (bitAt m)))/2
  unfold meanSign
  linarith

lemma context_defect_mass (hs : ShiftStationary μ) (hl : LegalPaths μ) (m : ℕ) :
    (historyRow hs (altWord false m)).pmf false *
      (windowLaw μ (m+1)).pmf (altWord false m) ≤ (fromPaths μ hs).bias := by
  let S := fromPaths μ hs
  let f := fun x : Words 2 => if bitAt 0 x = false ∧ bitAt 1 x = false then (1:ℝ) else 0
  have he : av (S.law (m+2)) (f ∘ sectionWord m 2) = S.bias := by
    rw [← defect_probability (fromPaths_legal μ hs hl)]
    unfold av Function.comp
    rw [sum_pmf_mul_comp (S.law (m+2)) (sectionWord m 2) f,
      show (S.law (m+2)).map (sectionWord m 2) = S.law 2 from S.window _ _ _ le_rfl]
    rfl
  rw [mul_comm,historyRow_mass]
  apply le_trans _ he.le
  apply atom_le_test
  · intro x
    unfold Function.comp f
    split <;> norm_num
  let w : Words (m+2) := Fin.snoc (altWord false m) false
  have h0 : bitAt m w = false := by
    simp only [bitAt,dite_eq_left (show m < m+2 by omega)]
    change (Fin.snoc (altWord false m) false : Words (m+2)) (Fin.last m).castSucc = _
    rw [Fin.snoc_castSucc]
    simp [altWord,altBit]
  have h1 : bitAt (m+1) w = false := by
    simp only [bitAt,dite_eq_left (show m+1 < m+2 by omega)]
    exact Fin.snoc_last _ _
  change f (sectionWord m 2 w) = 1
  have hu : bitAt 0 (sectionWord m 2 w) = bitAt m w := rfl
  have hv : bitAt 1 (sectionWord m 2 w) = bitAt (m+1) w := rfl
  simp only [f,hu,hv,h0,h1,↓reduceIte,and_self]

lemma context_beta (hs : ShiftStationary μ) (hl : LegalPaths μ)
    (hm : MarkovOrder μ (m+1)) :
    (contextProcess hs hl hm).beta = 1-alternatingMass μ m := by
  let P := windowLaw μ (m+1)
  have h : (contextChain hs hl m).bad = fun x => 1-alternatingIndicator x := by
    funext x
    have hn : altWord false m ≠ altWord true m := (contextChain hs hl m).distinct
    simp only [ReturnChain.bad, contextChain]
    by_cases hx : x = altWord false m
    · simp [alternatingIndicator,hx,hn]
    by_cases hy : x = altWord true m
    · simp [alternatingIndicator,hy,Ne.symm hn]
    simp [alternatingIndicator,hx,hy]
  change av P (contextChain hs hl m).bad = _
  rw [h,av_sub,av_const]
  simp [av,P,alternatingIndicator,mul_add,sum_add_distrib,alternatingMass]

end
run_cmd do
  for result in #[``atom_le_test, ``context_one_mass, ``context_defect_mass, ``context_beta] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
