import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryRow

/-! The Markov property gives the suffix transition rule for any
finite extension, including histories of zero probability. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset
noncomputable section

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) {n m : ℕ}

lemma suffix_atom (w : Words (m+n+1)) :
    historyAtom w ⊆ historyAtom (sectionWord n (m+1) w) := by
  intro x hx
  change readWindow _ _ x = w at hx
  change readWindow _ _ x = _
  subst w
  funext j
  simp only [sectionWord,bitAt,dif_pos (show n+j.val < m+n+1 by omega),readWindow]
  congr 1
  omega

lemma suffix_markov (hm : MarkovOrder μ (m+1)) (w : Words (m+n+1)) (b : Bool) :
    (windowLaw μ (m+n+2)).pmf (Fin.snoc w b) = (windowLaw μ (m+n+1)).pmf w *
      (historyRow hs (sectionWord n (m+1) w)).pmf b := by
  rcases ((windowLaw μ (m+n+1)).nonneg w).eq_or_lt with h|h
  · rw [← historyRow_mass hs,← h,zero_mul,zero_mul]
  have hw : 0 < (μ : Measure Paths).real (historyAtom w) := by
    rwa [stationary_word_mass hs (-↑(m+n:ℕ))] at h
  have hu := hw.trans_le (measureReal_mono (μ := (μ : Measure Paths)) (suffix_atom w))
  obtain ⟨x,hx,_⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show (μ : Measure Paths) (historyAtom w) ≠ 0 by
      intro hz
      simp [Measure.real,hz] at hw) (Filter.Eventually.of_forall (fun _ => True.intro))
  rw [history_extension hs hm w b (by omega) hx]
  congr 1
  apply mul_left_cancel₀ (show (windowLaw μ (m+1)).pmf (sectionWord n (m+1) w) ≠ 0 by
    rw [stationary_word_mass hs (-↑m)]
    exact hu.ne')
  rw [historyRow_mass hs,history_extension hs hm _ b le_rfl (suffix_atom w hx)]

lemma suffix_step (hm : MarkovOrder μ (m+1)) (n : ℕ) (f : Words (m+n+2) → ℝ) :
    av (windowLaw μ (m+n+2)) f = av (windowLaw μ (m+n+1)) (fun x =>
      av (historyRow hs (sectionWord n (m+1) x)) (fun b => f (Fin.snoc x b))) := by
  unfold av
  rw [← (Fin.snocEquiv fun _ : Fin (m+n+2) => Bool).sum_comp,
    Fintype.sum_prod_type,sum_comm]
  simp only [Fin.snocEquiv_apply,suffix_markov hs hm,mul_sum,mul_assoc]

end
run_cmd do
  for result in #[``suffix_atom, ``suffix_markov, ``suffix_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
