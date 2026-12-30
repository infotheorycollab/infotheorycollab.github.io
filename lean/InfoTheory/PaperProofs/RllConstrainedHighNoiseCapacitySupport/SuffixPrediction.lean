import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenAfter
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMarkov

/-! A suffix rule for next-symbol probabilities on finite words
implies the two-sided Markov property. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter InfoTheory.Bridge Finset
noncomputable section

variable {X : Type} [Fintype X] {H : HiddenBinary X} {m : ℕ}

lemma HiddenBinary.predict_suffix {b : Bool} {p : Words (m+1) → ℝ}
    (h : ∀ w, H.Predicts w b (p w)) (n : ℕ) (w : Words (m+n+1)) :
    H.Predicts w b (p (sectionWord n (m+1) w)) := by
  induction n with
  | zero =>
    have he : sectionWord 0 (m+1) w = w := by
      funext i
      simp [sectionWord,bitAt,i.isLt]
    rw [he]
    exact h _
  | succ n ih =>
    apply H.predict_longer
    have he : sectionWord (n+1) (m+1) w = sectionWord n (m+1) (back (m+n+1) w) := by
      funext j
      simp only [sectionWord,bitAt,dif_pos (show n+1+j.val < m+(n+1)+1 by omega),
        dif_pos (show n+j.val < m+n+1 by omega),back]
      exact congrArg w (Fin.ext (by simp; omega))
    rw [he]
    exact ih _

variable {μ : ProbabilityMeasure Paths} {b : Bool} {p : Words (m+1) → ℝ}

lemma HiddenBinary.predict_recent (hμ : Realizes H.source μ) (h : ∀ w, H.Predicts w b (p w))
    (a : ℤ) (n : ℕ) (s : Set Paths) (hs : MeasurableSet[recentSigma a (n+1)] s) :
    (∫ x in s, p (readWindow (a-m) (m+1) x) ∂(μ : Measure Paths)) =
      ∫ x in s, nextEvent a b x ∂(μ : Measure Paths) := by
  classical
  have hm := history_le a _ (recent_le_history a _ _ hs)
  obtain ⟨D,he⟩ := recent_word_event a (m+n)
    (recent_mono a (show n+1 ≤ m+n+1 by omega) s hs)
  let f := D.indicator (fun w => p (sectionWord n (m+1) w))
  let g := fun w : Words (m+n+2) =>
    D.indicator (fun _ => if w (Fin.last (m+n+1)) = b then (1:ℝ) else 0) (front (m+n+1) w)
  have hf : s.indicator (fun x => p (readWindow (a-m) (m+1) x)) =
      f ∘ readWindow (a-↑(m+n:ℕ)) (m+n+1) := by
    funext x
    have hr : sectionWord n (m+1) (readWindow (a-↑(m+n:ℕ)) (m+n+1) x) =
        readWindow (a-m) (m+1) x := by
      funext j
      simp only [sectionWord,bitAt,dif_pos (show n+j.val < m+n+1 by omega),readWindow]
      congr 1
      omega
    simp only [Function.comp_apply,Set.indicator,he,Set.mem_preimage,f,hr]
  have hg : s.indicator (nextEvent a b) = g ∘ readWindow (a-↑(m+n:ℕ)) (m+n+2) := by
    funext x
    have h1 : front (m+n+1) (readWindow (a-↑(m+n:ℕ)) (m+n+2) x) =
        readWindow (a-↑(m+n:ℕ)) (m+n+1) x := rfl
    simp only [Function.comp_apply,g,h1,Set.indicator,he,Set.mem_preimage,nextEvent,
      readWindow,Fin.val_last,show a-↑(m+n:ℕ)+↑(m+n+1:ℕ) = a+1 by omega]
  rw [← integral_indicator hm,← integral_indicator hm,hf,hg]
  simp only [Function.comp_apply,integral_realized hμ]
  unfold av
  conv => rhs; rw [← (Fin.snocEquiv fun _ : Fin (m+n+2) => Bool).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply Finset.sum_congr rfl; intro w _
  have hh (c : Bool) : front (m+n+1) (Fin.snoc w c) = w := by funext j; simp [front]
  have hx := H.predict_stat w b _ (HiddenBinary.predict_suffix h n w)
  by_cases hw : w ∈ D <;> simp [f,g,Fin.snocEquiv_apply,hh,Set.indicator,hw,hx]

end
run_cmd do
  for result in #[``HiddenBinary.predict_suffix, ``HiddenBinary.predict_recent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
